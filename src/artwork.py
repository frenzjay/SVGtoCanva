# HTML and SVG input. Never run scripts from design files.
import copy
import html
import math
from urllib.parse import urlsplit

SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"
ET.register_namespace("", SVG)
ET.register_namespace("xlink", XLINK)
ET.register_namespace("inkscape", "http://www.inkscape.org/namespaces/inkscape")
ARTWORK = (".html", ".htm", ".svg", ".svgz")
HTML_NOTE = "HTML uses the saved markup. For changes made in the browser, use the studio’s latest SVG download."
# INCLUDE_LIVE


def live_copy(source,destination,svg_id=None):
    """Write a separate studio, preserving original scripts without running them."""
    src = Path(source).expanduser().resolve(strict=True)
    dest = Path(destination).expanduser()
    if src.suffix.lower() not in (".htm",".html") or dest.suffix.lower() not in (".htm",".html"):
        raise ValueError("Choose an HTML input and an HTML output for the live copy.")
    if src.stat().st_size>64*1024*1024:
        raise ValueError("HTML exceeds 64 MB.")
    raw = src.read_bytes()
    if re.search(rb'<script id="[^"]+-live-script" data-svg-id=', raw) and b"Save styled SVG" in raw:
        raise ValueError("This copy already includes the Save styled SVG button.")
    key = html.escape((svg_id or "").lstrip("#"),quote=True)
    script = (f'\n<script id="svgtocanva-live-script" data-svg-id="{key}">\n'+LIVE_SCRIPT+'\n</script>\n').encode()
    i = raw.lower().rfind(b"</body")
    if i<0:
        i = len(raw)
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw[:i]+script+raw[i:])
    return dest


INHERITED = set(("color fill fill-opacity fill-rule visibility stroke stroke-opacity stroke-width "
                 "stroke-linecap stroke-linejoin stroke-dasharray stroke-dashoffset stroke-miterlimit "
                 "paint-order font font-family font-size font-style font-weight font-stretch font-variant "
                 "text-anchor text-rendering text-decoration letter-spacing word-spacing direction "
                 "writing-mode dominant-baseline shape-rendering white-space").split())


def tag_name(el):
    return el.tag.split("}")[-1] if isinstance(el.tag, str) else ""


def xml_bytes(root):
    return ET.tostring(root, encoding="utf-8", xml_declaration=True)


def dimensions(node):
    view = re.split(r"[\s,]+", node.get("viewBox", "").strip())
    def size(key, index, default):
        text = node.get(key, "").strip()
        if not text or text.endswith("%"):
            text = view[index] if len(view) == 4 else ""
        m = re.fullmatch(r"([+-]?[\d.]+(?:[eE][+-]?\d+)?)([a-z]*)", text)
        if m:
            n = float(m[1])*{"mm":96/25.4, "cm":96/2.54, "pt":96/72, "in":96, "pc":16, "em":16}.get(m[2], 1)
            if math.isfinite(n) and n>0:
                return n
        return default
    return size("width", 2, 300), size("height", 3, 150)


def css_parts(value, separator):
    # Commas, semicolons and braces in quoted strings and data URIs are literal.
    first, depth, quoted, escape = 0, 0, "", False
    for i, c in enumerate(value):
        if escape:
            escape = False
        elif c == "\\":
            escape = True
        elif quoted:
            if c == quoted:
                quoted = ""
        elif c in "'\"":
            quoted = c
        elif c in "([":
            depth += 1
        elif c in ")]":
            depth = max(0, depth-1)
        elif c in separator and not depth:
            yield value[first:i].strip(), c
            first = i+1
    if first < len(value):
        yield value[first:].strip(), ""


def declarations(raw):
    for pair,_ in css_parts(raw, ";"):
        k,_,v = pair.partition(":")
        k = k.strip()
        if k and v.strip():
            val = re.sub(r"\s*!important\s*$", "", v.strip(), flags=re.I)
            yield (k if k.startswith("--") else k.lower()), val, val != v.strip()


def css_rules(raw):
    raw = re.sub(r"/\*.*?\*/", "", raw, flags=re.S)
    # Ignore conditional blocks when no browser viewport is available.
    depth, selector, block = 0, "", []
    for piece, mark in css_parts(raw, "{};"):
        if mark == "{":
            if not depth:
                selector, block = piece, []
            depth += 1
        elif mark == "}":
            depth = max(0, depth-1)
            if depth == 0 and selector:
                yield selector, "".join(block)+piece
                selector = ""
        elif not depth and piece.lower().startswith("@import"):
            yield piece+";", None
        elif depth == 1:
            block.append(piece+mark)


def html_artwork(data, svg_id, notes):
    try:
        from bs4 import BeautifulSoup
        from bs4.formatter import XMLFormatter
        import html5lib
    except ImportError as exc:
        raise ValueError("HTML files need beautifulsoup4 and html5lib. SVG files work without them.") from exc
    soup = BeautifulSoup(data, "html5lib", from_encoding="utf-8")
    if svg_id:
        art = soup.find("svg", id=svg_id.lstrip("#"))
        if art is None:
            raise ValueError(f"No SVG with ID {svg_id} was found.")
    else:
        choices = [t for t in soup.find_all("svg") if not t.find_parent(["svg","template","button","nav"])]
        if not choices:
            raise ValueError("No inline SVG artwork found. Save the SVG from the live editor first.")
        def score(el):
            w, h = dimensions(el)
            count = len(el.find_all(["text","path","image","rect","ellipse","circle","line","polygon","use","polyline"]))
            hidden = el.has_attr("hidden") or re.search(r"display\s*:\s*none", el.get("style",""), re.I)
            return (not hidden and count > 0, min(w*h,1e8)*(1+math.log1p(count)),count)
        art = max(choices, key=score)
        if len(choices)>1:
            notes.append("Selected "+("#"+art["id"] if art.get("id") else "the largest SVG")+". Use --svg-id to select another.")
    notes.append(HTML_NOTE)
    # Pull in definitions kept in an HTML sprite outside this SVG.
    ids = {q.get("id") for q in art.find_all(id=True)}
    seen = set()
    def refs(node):
        for el in [node,*node.find_all()]:
            for key,val in el.attrs.items():
                if not isinstance(val,str):
                    continue
                if key in ("href","xlink:href") and val.startswith("#"):
                    yield val[1:]
                yield from re.findall(r"url\(\s*['\"]?#([^)'\"\s]+)", val)
    pending = list(refs(art))
    while pending:
        key = pending.pop()
        if key in ids or key in seen:
            continue
        seen.add(key)
        target = soup.find(id=key)
        if target and target.find_parent("svg") and art not in target.parents and not target.find(id=art.get("id","")):
            defs = art.find("defs")
            if defs is None:
                defs = soup.new_tag("defs")
                art.insert(0, defs)
            defs.append(copy.deepcopy(target))
            ids.update(q.get("id") for q in target.find_all(id=True))
            pending.extend(refs(target))
    # Resolve selectors in the original HTML context, including ancestor selectors
    # that would stop matching once the SVG is removed from its page.
    ancestors = list(reversed([p for p in art.parents if p.name != "[document]"]))
    elements = ancestors + [art] + art.find_all()
    hits = {id(el):{} for el in elements}
    def apply(el, props, rank):
        table = hits[id(el)]
        for key, val, important in props:
            priority = (important, *rank)
            if key not in table or table[key][0] <= priority:
                table[key] = (priority, val)
    imports, fonts = [], []
    for link in soup.find_all("link",href=True):
        if "stylesheet" in link.get("rel",[]):
            url = link["href"]
            if urlsplit(url).scheme in ("https","http"):
                imports.append('@import url("'+url.replace('"','%22')+'");')
            else:
                notes.append("A local stylesheet was not loaded. Use a live SVG export for linked styles.")
    for style in soup.find_all("style"):
        inside = any(p is art for p in style.parents)
        for selector, body in css_rules(style.string or style.get_text()):
            if body is None:
                if not inside:
                    imports.append(selector)
            elif selector.lower()=="@font-face":
                if not inside:
                    fonts.append("@font-face{"+body+"}")
            elif not selector.startswith("@"):
                props = [(k,v,i) for k,v,i in declarations(body)
                         if k not in ("box-sizing","cursor","transition","pointer-events") and not k.startswith("-webkit-")]
                if not props:
                    continue
                for sel,_ in css_parts(selector,","):
                    rank = (0,sel.count("#"),len(re.findall(r"[.:\[]",sel)),len(re.findall(r"(?:^|[\s>+~])[a-zA-Z]",sel)))
                    try:
                        matched = soup.select(sel)
                    except (ValueError, SyntaxError, NotImplementedError):
                        continue
                    for el in matched:
                        if id(el) in hits:
                            apply(el,props,rank)
    inherited, variables = {}, {}
    ancestor_ids = {id(a) for a in ancestors}
    for el in elements:
        local = hits[id(el)]
        apply(el, declarations(el.get("style","")), (1,0,0,0))
        props = {k:v for k,(_,v) in local.items()}
        if el is art:
            for k,v in inherited.items():
                if not el.has_attr(k):
                    props.setdefault(k,v)
        elif id(el) in ancestor_ids:
            inherited.update({k:v for k,v in props.items() if k in INHERITED or k.startswith("--")})
            continue
        env = variables.get(id(el.parent),{}).copy()
        env.update({k:v for k,v in props.items() if k.startswith("--")})
        variables[id(el)] = env
        def resolve(value):
            for _ in range(12):
                updated = re.sub(r"var\(\s*(--[\w-]+)\s*(?:,\s*([^()]*))?\)",
                    lambda m:env.get(m[1],m[2] or m[0]), value)
                if updated==value or len(updated)>100000:
                    break
                value = updated
            return value
        for k,v in el.attrs.items():
            if isinstance(v,str) and "var(" in v and k!="style":
                el[k] = resolve(v)
        if props:
            el["style"] = ";".join(k+":"+resolve(v)+(" !important" if k in local and local[k][0][0] else "")
                                  for k,v in props.items())
    for key, n in zip(("width","height"),dimensions(art)):
        if not art.get(key) or art[key].endswith("%"):
            art[key] = f"{n:g}"
    # html5lib's SVG case table predates feDropShadow.
    for el in art.find_all("fedropshadow"):
        el.name = "feDropShadow"
    if imports or fonts:
        s = soup.new_tag("style")
        s.string = "\n".join(dict.fromkeys(imports+fonts))
        art.insert(0,s)
    art["xmlns"],art["xmlns:xlink"] = SVG, XLINK
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'+art.decode(formatter=XMLFormatter.REGISTRY["minimal"])).encode()


def source_artwork(path, svg_id=None):
    notes = []
    ext = path.suffix.lower()
    with (gzip.open if ext == ".svgz" else open)(path,"rb") as f:
        data = f.read(64*1024*1024+1)
    if len(data)>64*1024*1024:
        raise ValueError("Design exceeds 64 MB. Split it into smaller source files.")
    if ext in (".html",".htm"):
        data = html_artwork(data, svg_id, notes)
    if b"<!ENTITY" in data.upper().replace(b"\0", b""):
        raise ValueError("Remove XML entity declarations before importing.")
    root = ET.fromstring(data)
    if tag_name(root)!="svg":
        raise ValueError("Expected an SVG drawing.")
    changed = False
    for el in root.iter():
        for child in list(el):
            if tag_name(child).lower()=="script":
                el.remove(child)
                changed = True
        for key,val in list(el.attrib.items()):
            name = key.split("}")[-1].lower()
            if name.startswith("on") or (name in ("href","src") and val.lstrip().lower().startswith("javascript:")):
                del el.attrib[key]
                changed = True
    if changed:
        notes.append("Removed scripts and event handlers.")
        data = xml_bytes(root)
    if any(tag_name(el)=="image" and (el.get("href") or el.get("{"+XLINK+"}href") or "").startswith(("http","./","../")) for el in root.iter()):
        notes.append("Linked images may need to be embedded before sharing.")
    return data,root,notes


def preview_bytes(root):
    w,h = dimensions(root)
    if not root.get("viewBox"):
        root.set("viewBox",f"0 0 {w} {h}")
    fit = min(1450/w,900/h)
    root.set("width",str(max(1,round(w*fit))))
    root.set("height",str(max(1,round(h*fit))))
    return xml_bytes(root)


def preserve_effects(root, notes, movable=False):
    """Isolate unsupported decorative effects, in z order, on a PPTX-only copy.

    Render in the page viewport. The JS writer places these pictures directly in
    page coordinates, so rotated parents do not move or fade them a second time.
    """
    filters = {e.get("id"):e for e in root.iter() if tag_name(e)=="filter" and e.get("id")}
    effects = []
    used_ids = {e.get("id") for e in root.iter() if e.get("id")}
    def prop(el,key):
        return next((v for k,v,_ in declarations(el.get("style","")) if k==key),el.get(key,""))
    def link(val):
        hit = re.fullmatch(r"""url\(\s*['"]?#([^)'"]+)['"]?\s*\)""",val)
        return hit[1] if hit else ""
    def collect(parent,depth=0):
        if depth>80:
            raise ValueError("Too many nested groups in SVG.")
        visible_children=[node for node in parent if tag_name(node) not in
                          ("defs","style","symbol","clipPath","mask","filter","pattern","metadata","title","desc")
                          and prop(node,"display")!="none" and prop(node,"visibility")!="hidden"]
        for node in visible_children:
            effect_id = link(prop(node,"filter"))
            filt = filters.get(effect_id)
            clip = link(prop(node,"clip-path")) or link(prop(node,"mask"))
            if filt is not None or clip:
                text = any(tag_name(el) in ("text","textPath","use") for el in node.iter())
                if not text:
                    kind = "replace"
                    # Move illustrated objects with their highlights and shadows.
                    # Keep individual shapes and every text-bearing group native.
                    illustration = (movable and tag_name(node)=="g" and len(node)>1 and
                                    (depth>0 or len(visible_children)>1))
                    if not clip and len(filt)==1 and tag_name(filt[0])=="feDropShadow" and not illustration:
                        kind = "shadow"
                    elif not clip and len(filt)>1 and tag_name(filt[-1])=="feBlend" and filt[-1].get("in")=="SourceGraphic" and filt[-1].get("in2")==filt[-2].get("result"):
                        kind = "overlay"
                    node_id = node.get("id")
                    if not node_id:
                        node_id = f"effect-source-{len(effects)+1}"
                        while node_id in used_ids:
                            node_id += "-layer"
                        used_ids.add(node_id)
                        node.set("id",node_id)
                        if not node.get("aria-label"):
                            material=next((link(e.get("fill","")) for e in node.iter()
                                           if link(e.get("fill",""))),"")
                            label=material or effect_id or clip
                            node.set("aria-label",f"{label.replace('-', ' ')} {len(effects)+1}")
                    effects.append((node_id,kind,parent,node,effect_id or clip))
                    if kind=="replace":
                        continue
            collect(node,depth+1)
    collect(root)
    if not effects:
        return
    try:
        import gi
        gi.require_version("Rsvg","2.0")
        from gi.repository import Rsvg, GLib
        from PIL import Image
    except (ImportError,ValueError):
        notes.append("Install librsvg and Pillow to include complex effect layers.")
        return
    w,h = dimensions(root)
    scale = min(2.,1440/max(w,h))
    width,height = max(1,round(w*scale)),max(1,round(h*scale))
    def renderer(shadow=False, unclipped=False):
        stage = copy.deepcopy(root)
        stage.set("width",str(width))
        stage.set("height",str(height))
        if not stage.get("viewBox"):
            stage.set("viewBox",f"0 0 {w} {h}")
        by_id = {el.get("id"):el for el in stage.iter() if el.get("id")}
        for key,kind,_,_,ident in effects:
            if unclipped and kind=="replace" and ident not in filters:
                by_id[key].set("style",by_id[key].get("style","")+";clip-path:none !important;mask:none !important")
            if kind=="shadow" and not shadow:
                by_id[key].set("style",by_id[key].get("style","")+";filter:none !important")
            elif kind=="overlay" and not shadow:
                filt = by_id[ident]
                if tag_name(filt[-1])=="feBlend":
                    filt.remove(filt[-1])
            elif kind=="shadow" and shadow:
                filt = by_id[ident]
                if tag_name(filt[0])!="feDropShadow":
                    continue
                drop = filt[0]
                filt.remove(drop)
                def add(tag, attrs):
                    ET.SubElement(filt,"{"+SVG+"}"+tag,attrs)
                add("feGaussianBlur",{"in":"SourceAlpha","stdDeviation":drop.get("stdDeviation","2")})
                add("feOffset",{"dx":drop.get("dx","2"),"dy":drop.get("dy","2"),"result":"shift"})
                add("feFlood",{"flood-color":prop(drop,"flood-color") or "black","flood-opacity":prop(drop,"flood-opacity") or "1"})
                add("feComposite",{"operator":"in","in2":"shift"})
        return Rsvg.Handle.new_from_data(xml_bytes(stage))
    handles = {}
    done = 0
    for key,kind,parent,node,ident in effects:
        if done>=64:
            notes.append("Stopped after 64 effects. Remaining shapes use approximations.")
            break
        try:
            shadow = kind=="shadow"
            if shadow not in handles:
                handles[shadow] = renderer(shadow)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                pix = handles[shadow].get_pixbuf_sub("#"+key)
            if not pix or (pix.get_width(),pix.get_height())!=(width,height):
                raise ValueError("invalid rendering dimensions")
            if kind=="replace" and ident not in filters and not prop(node,"filter"):
                # Ignore redundant clipping only after comparing the rendered ink.
                if "unclipped" not in handles:
                    handles["unclipped"] = renderer(unclipped=True)
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore")
                    plain = handles["unclipped"].get_pixbuf_sub("#"+key)
                if plain and plain.get_pixels()==pix.get_pixels():
                    for attr in ("mask","clip-path"):
                        node.attrib.pop(attr,None)
                    node.set("style",node.get("style","")+";clip-path:none;mask:none")
                    continue
            bitmap = Image.frombytes("RGBA",(width,height),pix.get_pixels(),"raw","RGBA",pix.get_rowstride())
            bounds = bitmap.getbbox()
            if not bounds:
                if kind=="replace":
                    parent.remove(node)
                continue
            stream = io.BytesIO()
            bitmap.crop(bounds).save(stream,format="PNG",compress_level=3)
            x,y,x2,y2 = bounds
            picture = ET.Element("{"+SVG+"}image",{
                "aria-label":(node.get("aria-label") or key) if movable and kind=="replace" else ident+" · "+kind,"data-page-effect":"true",
                "x":str(x*w/width),"y":str(y*h/height),
                "width":str((x2-x)*w/width),"height":str((y2-y)*h/height),
                "href":"data:image/png;base64,"+base64.b64encode(stream.getvalue()).decode("ascii")})
            index = list(parent).index(node)
            if kind=="replace":
                parent.remove(node)
            else:
                node.attrib.pop("filter",None)
                node.set("style",node.get("style","")+";filter:none")
            parent.insert(index+(kind=="overlay"),picture)
            done += 1
        except (ValueError,TypeError,RuntimeError,GLib.Error) as exc:
            notes.append(f"Could not render {ident}. {exc}")
    if done:
        notes.append(f"{done} illustrations and effects are separate transparent pictures. Text remains editable.")


def raster_source(root,scale=1):
    """Use the same SVG renderer and font selection as the desktop preview."""
    import gi
    gi.require_version("Rsvg","2.0")
    from gi.repository import Rsvg
    w,h = dimensions(root)
    width,height = max(1,round(w*scale)),max(1,round(h*scale))
    if max(width,height)>12000 or width*height>36000000:
        raise ValueError("The rendered SVG would exceed 36 megapixels or 12,000 pixels per edge. Reduce its dimensions first.")
    if not root.get("viewBox"):
        root.set("viewBox",f"0 0 {w} {h}")
    root.set("width",str(width))
    root.set("height",str(height))
    return Rsvg.Handle.new_from_data(xml_bytes(root)),width,height


def render_pixels(handle, width, height, ident=None):
    from PIL import Image
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        pix = handle.get_pixbuf_sub("#"+ident) if ident else handle.get_pixbuf()
    if not pix or (pix.get_width(),pix.get_height())!=(width,height):
        raise ValueError("Could not render the full SVG at its requested size.")
    return Image.frombytes("RGBA",(width,height),pix.get_pixels(),"raw","RGBA",pix.get_rowstride())


def png_data(bitmap):
    stream = io.BytesIO()
    bitmap.save(stream,format="PNG",compress_level=6)
    return stream.getvalue()


def png_artwork(data,scale=1):
    if not data:
        raise ValueError("PNG export requires an HTML, SVG or SVGZ design.")
    return png_data(render_pixels(*raster_source(ET.fromstring(data),scale)))


def picture_artwork(root,mode,notes,scale=1):
    """Preserve the rendered appearance without relying on a slide font engine."""
    width,height = dimensions(root)
    page = ET.Element("{"+SVG+"}svg",width=str(width),height=str(height))
    def add(bitmap,name):
        bounds = bitmap.getbbox() if mode=="layers" else (0,0,bitmap.width,bitmap.height)
        if not bounds:
            return
        x,y,right,bottom = bounds
        sx,sy = width/bitmap.width,height/bitmap.height
        payload = png_data(bitmap.crop(bounds))
        ET.SubElement(page,"{"+SVG+"}image",{
            "aria-label":name,"x":str(x*sx),"y":str(y*sy),
            "width":str((right-x)*sx),"height":str((bottom-y)*sy),
            "href":"data:image/png;base64,"+base64.b64encode(payload).decode("ascii")})
    if mode=="exact":
        add(render_pixels(*raster_source(root,scale)),"Original SVG appearance")
        notes.append("One full-page picture. Text, outlines and gradients keep the preview appearance.")
        return page
    ignored = {"defs","desc","metadata","style","title","symbol","linearGradient","radialGradient",
               "clipPath","mask","filter","marker","pattern","script"}
    def visible_children(el):
        return [c for c in el if tag_name(c) not in ignored and c.get("display")!="none"]
    def isolated(el):
        style = dict((k,v) for k,v,_ in declarations(el.get("style","")))
        return any(style.get(k,el.get(k,"none")) not in ("","none","normal","1","1.00","1.0")
                   for k in ("filter","clip-path","mask","opacity","mix-blend-mode"))
    # Blends depend on what is behind them. Render their backdrop up to that
    # point as a unit, retaining separately movable layers above the blend.
    top = visible_children(root)
    cutoff = -1
    for i,child in enumerate(top):
        if any(re.search(r"mix-blend-mode\s*:\s*(?!normal\b)",e.get("style","")) or
               e.get("mix-blend-mode","normal")!="normal" for e in child.iter()):
            cutoff=i
    if cutoff>=0:
        background = copy.deepcopy(root)
        for c in visible_children(background)[cutoff+1:]:
            background.remove(c)
        add(render_pixels(*raster_source(background,scale)),"Blended background")
    items = []
    ids = {e.get("id") for e in root.iter() if e.get("id")}
    def collect(node,level):
        kids = visible_children(node)
        # Never split a shared shadow, a mask, or overlapping title strokes.
        split = (tag_name(node)=="g" and kids and level<4 and not isolated(node)
                 and len(kids)<25 and not any(tag_name(k)=="image" for k in kids))
        if split and len(kids)>1 and all(tag_name(k)=="text" for k in kids):
            positions = {(k.get("x"),"".join(k.itertext()).strip()) for k in kids}
            split = len(positions)==len(kids)
        if split:
            for child in kids:
                collect(child,level+1)
            return
        name = node.get("aria-label") or node.get("id") or next((
            "".join(t.itertext()).strip() for t in node.iter() if tag_name(t)=="text"),"")
        key = node.get("id")
        if not key:
            key="artwork-"+str(len(items)+1)
            while key in ids:key+="-part"
            ids.add(key)
            node.set("id",key)
        items.append((key,name[:100] or f"{tag_name(node)} {len(items)+1}"))
    for node in top[cutoff+1:]:
        collect(node,0)
    if len(items)>128:
        raise ValueError("More than 128 artwork layers. Group related objects or choose Exact look.")
    if items:
        handle,w,h = raster_source(root,scale)
        for key,name in items:
            add(render_pixels(handle,w,h,key),name)
    if not len(page):
        raise ValueError("No visible SVG artwork found.")
    notes.append(f"{len(page)} movable picture layers. The lettering stays inside each graphic. Blends may vary slightly.")
    return page


def match_preview_fonts(root,notes):
    """Resolve missing SVG font families on the same system as librsvg."""
    tool = shutil.which("fc-match")
    if not tool:
        return
    resolved = {}
    for el in root.iter():
        if tag_name(el) not in ("svg","g","text","tspan","a","textPath"):
            continue
        inline = {k:v for k,v,_ in declarations(el.get("style",""))}
        raw = inline.get("font-family",el.get("font-family",""))
        if not raw or raw.lower() in ("inherit","unset","initial") or len(raw)>512:
            continue
        families = [s.strip().strip("'\u0022") for s in raw.split(",")]
        if not families[0] or any(":" in f for f in families):
            continue
        if raw not in resolved:
            if len(resolved)>=128:
                break
            try:
                found = subprocess.check_output([tool,"-f","%{family[0]}","--",",".join(families)],
                                                text=True,timeout=2).strip()
            except (OSError,subprocess.SubprocessError):
                found = ""
            resolved[raw] = found
            if found and found.casefold()!=families[0].casefold():
                notes.append(f"Preview font for {families[0]} is {found}. Using {found} for editable text.")
        found = resolved[raw]
        if found and found.casefold()!=families[0].casefold():
            el.set("font-family",found)
            el.set("style",el.get("style","")+f";font-family:{found}")


def outline_picture(node):
    """Render just the stroke and depth in the local text coordinate space.

    A single opaque silhouette beneath the live face tolerates small differences
    between the preview and the slide editor's glyph positioning.
    """
    a,runs=node["attrs"],node["runs"]
    size=a["size"]
    outlines=[r["style"].get("outline",{}) for r in runs]
    back=outlines[0].get("back")
    radius=max([item.get("radius",0) for item in outlines]+[0])
    if not radius or size<=0:
        return None
    pad=size+radius
    if back:
        pad+=max(abs(back["dx"]),abs(back["dy"]))+back["radius"]
    # Reserve enough space for wide scripts and italic overshoot, then trim.
    advance=max(a["width"],sum(len(r["str"])*(r["style"]["size"]*1.7+
                abs(r["style"].get("letter-spacing",0))) for r in runs))
    anchor=a.get("anchor","start")
    if anchor not in ("start","middle","end"):
        anchor="start"
    left=-pad-advance*{"start":0,"middle":.5,"end":1}[anchor]
    top=-pad-1.1*size
    width=math.ceil(advance+2*pad)
    height=math.ceil(2*pad+size*1.6)
    if width<=0 or height<=0:
        return None
    scale=min(3,5500/width,3000/height,math.sqrt(9000000/(width*height)))
    if size*scale<3:
        return None
    root=ET.Element("{"+SVG+"}svg",width=str(width),height=str(height),
                    viewBox=f"{left} {top} {width} {height}",preserveAspectRatio="none")
    def paint(offset):
        text=ET.SubElement(root,"{"+SVG+"}text",{
            "x":str(offset["dx"] if offset else 0),"y":str(offset["dy"] if offset else 0),
            "text-anchor":anchor,"stroke-linejoin":"round",
            "{http://www.w3.org/XML/1998/namespace}space":"preserve"})
        for run,edge in zip(runs,outlines):
            style=run["style"]
            ink=offset or edge
            color=ink.get("ink","none")
            attrs={"font-family":style["family"],"font-size":str(style["size"]),
                   "font-weight":str(style.get("font-weight") or "400"),
                   "font-style":str(style.get("font-style") or "normal"),
                   "letter-spacing":str(style.get("letter-spacing",0)),
                   "fill":color,"stroke":color,"stroke-width":str(ink.get("radius",0)*2),
                   "opacity":str(ink.get("alpha",1))}
            ET.SubElement(text,"{"+SVG+"}tspan",attrs).text=run["str"]
    if back:
        paint(back)
    paint(None)
    bitmap=render_pixels(*raster_source(root,scale))
    bounds=bitmap.getbbox()
    if not bounds:
        return None
    x,y,x2,y2=bounds
    sx,sy=width/bitmap.width,height/bitmap.height
    # A regular slide text frame is centered on the cap line. Position the
    # artwork from the same anchor, independent of the parent SVG transforms.
    dy=(.36-a.get("baseline",.38))*size
    graphic={"x":a["x"]+left+x*sx,"y":a["y"]+top+y*sy+dy,
             "width":(x2-x)*sx,"height":(y2-y)*sy,
             "href":"data:image/png;base64,"+base64.b64encode(png_data(bitmap.crop(bounds))).decode("ascii")}
    return {"tag":"image","name":"Outline and shadow" if back else "Outline","attrs":graphic}


def compact_outlines(model_file,page):
    """Decorate each stroked text field with at most one removable picture."""
    model=json.loads(model_file.read_text(encoding="utf-8"))
    original=[e for e in ET.fromstring(page.artwork).iter() if tag_name(e)=="text"]
    linked=set()
    count=0
    skipped=0
    def visit(node):
        nonlocal count,skipped
        if node["tag"]=="g":
            node["children"]=[visit(child) for child in node["children"]]
            return node
        if node["tag"]!="text" or not any(r["style"].get("outline") for r in node["runs"]):
            return node
        try:
            picture=outline_picture(node)
        except (ValueError,RuntimeError,ImportError,OSError,OverflowError):
            picture=None
        if picture is None:
            skipped+=1
            return node
        indices=[node.get("sourceIndex")]
        back=node["runs"][0]["style"].get("outline",{}).get("back")
        if back:
            indices.append(back.get("sourceIndex"))
        label="".join(r["str"] for r in node["runs"])
        if all(isinstance(i,int) and 0<=i<len(original) and not len(original[i])
               and " ".join((original[i].text or "").split())==" ".join(label.split())
               for i in indices) and not linked.intersection(indices):
            page.lettering.append((label,tuple(indices)))
            linked.update(indices)
        for r in node["runs"]:
            style=r["style"]
            if style.pop("outline",None):
                style["stroke"]="none"
                style.pop("shadow",None)
                style.pop("glow",None)
        count+=1
        return {"tag":"g","attrs":{},"name":(node.get("name") or "Heading")+" with outline",
                "matrix":node.pop("matrix",[1,0,0,1,0,0]),"outlineGroup":True,
                "children":[picture,node]}
    visit(model["root"])
    if count:
        model_file.write_text(json.dumps(model,ensure_ascii=False,separators=(",",":")),encoding="utf-8")
        page.objects+=count
        page.images+=count
        page.groups+=count
        page.warnings.insert(0,f"{count} outline graphics. Each heading is one live text box. The separate outline stays fixed when you type in Canva.")
    if skipped:
        page.warnings.append(f"{skipped} outlines could not be rendered. Their text remains editable.")
