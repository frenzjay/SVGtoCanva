#!/usr/bin/env python3
"""SVGtoCanva • portable Python desktop app and command-line converter.

Run python3 SVGtoCanva.py for the window, or use --help for batch exports.
Python handles file selection, page planning, validation and OOXML packaging.
The bundled JavaScript engine uses Node.js 22.15+ and includes Mozilla PDF.js.
No upload, local server, external fonts or pip installation is required here.
"""
from __future__ import annotations

import argparse
import base64
import contextlib
from dataclasses import dataclass, field
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import uuid
import warnings
import xml.etree.ElementTree as ET
from zipfile import ZIP_DEFLATED, ZipFile

# INCLUDE_ARTWORK

APP = "SVGtoCanva"
ENTRY = APP + ".py"
FORMATS = ARTWORK + (".pdf", ".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp", ".tif", ".tiff")
SIZES = {"original": ("Original dimensions", None),
         "wide": ("Presentation · 16∶9", (1920, 1080)),
         "a4": ("A4 · portrait", (210 / 25.4 * 96, 297 / 25.4 * 96)),
         "landscape": ("A4 · landscape", (297 / 25.4 * 96, 210 / 25.4 * 96)),
         "square": ("Square · 1080 × 1080", (1080, 1080)),
         "portrait": ("Post · 1080 × 1350", (1080, 1350)),
         "story": ("Story · 1080 × 1920", (1080, 1920))}
MODES = {"auto": "Combine matching sizes", "individual": "One file per page"}
SVG_NS = {"http://www.w3.org/1999/xlink": "xlink:", "http://www.inkscape.org/namespaces/inkscape": "inkscape:"}


def desktop():
    with contextlib.suppress(OSError, subprocess.SubprocessError):
        folder = subprocess.check_output(["xdg-user-dir", "DESKTOP"], timeout=3, text=True).strip()
        if folder and Path(folder).is_dir() and Path(folder) != Path.home():
            return Path(folder)
    return Path.home() / "Desktop"


def package_files():
    """Only distribute release files. Never copy other files from the project."""
    source = Path(__file__).resolve()
    yield source, Path(ENTRY)
    root = source.parent
    if not (root/"src"/"app.py").is_file():
        return
    sources = ("app.py", "artwork.py", "build.py", "test_svgtocanva.py", "live.js",
               "design.js", "paths.js", "pdf-bridge.js", "pdf-shims.js", "pdf.js",
               "pptx.js", "runtime.mjs", "svg.js")
    release = [Path("README.md"), *(Path("src")/name for name in sources)]
    # Examples linked from the README never load automatically.
    release.extend(Path("demo")/name for name in ("paper-garden.svg", "paper-garden.pptx", "edited.png", "canva-editor.png"))
    for name in release:
        file = root/name
        if file.is_file() and not file.is_symlink() and not file.parent.is_symlink():
            yield file, name


def install():
    """Copy the release folder when available and update the Desktop entry."""
    home = desktop()
    home.mkdir(parents=True,exist_ok=True)
    target = home/ENTRY
    folder = home/APP
    files = list(package_files())
    if len(files)>1 and Path(__file__).resolve().parent!=folder.resolve():
        if folder.exists() or folder.is_symlink():
            if folder.is_symlink() or not folder.is_dir() or any(
                not (folder/name).is_file() or (folder/name).read_bytes()!=file.read_bytes()
                for file,name in files):
                raise FileExistsError(f"{folder} already contains a different version. Left it unchanged.")
        else:
            with tempfile.TemporaryDirectory(dir=home) as tmp:
                staged = Path(tmp)/APP
                for file,name in files:
                    (staged/name).parent.mkdir(parents=True,exist_ok=True)
                    shutil.copy2(file,staged/name)
                (staged/target.name).chmod(0o755)
                staged.rename(folder)
    return install_entry(target)


def install_entry(target):
    source = Path(__file__).resolve()
    if target.resolve() == source:
        return target
    if target.exists():
        old = target.read_bytes()
        if old == source.read_bytes():
            return target
        previous = "4761e8cc7c4d550cfdd703edba4633ebac42726464d18035cb619746a833e717"
        if target.is_symlink() or hashlib.sha256(old).hexdigest() != previous:
            raise FileExistsError(f"{target} differs from the previous release and was left in place.")
        backup = target.with_suffix(".py.bak")
        if not backup.exists():
            with backup.open("xb") as f:
                f.write(old)
        if backup.read_bytes() != old:
            raise FileExistsError(f"Existing backup differs at {backup}. No files were replaced.")
        with tempfile.TemporaryDirectory(dir=target.parent) as temp:
            staged = Path(temp)/target.name
            shutil.copyfile(source, staged)
            staged.chmod(0o755)
            if target.is_symlink() or target.read_bytes() != old:
                raise FileExistsError("Desktop app changed during update. Skipped.")
            os.replace(staged,target)
        return target
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, target.open("xb") as dst:
        shutil.copyfileobj(src, dst)
    target.chmod(0o755)
    return target


def find_node():
    choices = [shutil.which("node"), "/usr/bin/node", "/usr/local/bin/node"]
    choices.extend(sorted((Path.home()/".nvm/versions/node").glob("*/bin/node"), reverse=True))
    for name in choices:
        if name and Path(name).is_file():
            with contextlib.suppress(OSError, ValueError, subprocess.SubprocessError):
                ver = subprocess.check_output([str(name), "-v"], text=True, timeout=5).strip()
                if tuple(map(int, ver.lstrip("v").split(".")[:2])) >= (22, 15):
                    return str(name)
    raise RuntimeError("Node.js 22.15 or later is needed to run the bundled converter.")


def parse_svg(root):
    def convert(el, depth=0):
        if depth > 80:
            raise ValueError("SVG contains too many nested groups.")
        attrs = {}
        for key, value in el.attrib.items():
            ns, _, name = key.rpartition("}")
            attrs[SVG_NS.get(ns.lstrip("{"), "")+name] = value
        children = [el.text] if el.text else []
        for child in el:
            children.append(convert(child, depth+1))
            if child.tail:
                children.append(child.tail)
        tag = el.tag.split("}")[-1]
        return [tag, attrs, children]
    return convert(root)


@dataclass
class Page:
    id: str
    title: str
    width: float
    height: float
    objects: int
    groups: int
    texts: int
    shapes: int
    images: int
    gradients: int
    warnings: list = field(default_factory=list)
    fonts: list = field(default_factory=list)
    artwork: bytes | None = None
    source_notes: list = field(default_factory=list)
    lettering: list = field(default_factory=list)
    svg_only: bool = False
    variant: str = "canva"

    def layout(self, size):
        target = SIZES[size][1] or (self.width, self.height)
        # PowerPoint permits page edges between 1 and 56 inches.
        smallest, largest = min(target), max(target)
        if smallest <= 0 or largest / smallest > 56:
            raise ValueError("This aspect ratio needs a page preset. Choose A4 or Presentation.")
        factor = min(56*96/largest, max(1., 96/smallest))
        width, height = (round(x*factor*9525)/9525 for x in target)
        scale = min(width/self.width, height/self.height)
        dx, dy = (width-self.width*scale)/2, (height-self.height*scale)/2
        return dict(id=self.id, width=width, height=height, matrix=[scale, 0, 0, scale, dx, dy])


def plan(pages, size="original", mode="auto", group=False):
    """Keep page order. Split consecutive runs of sizes or large import sets."""
    decks = []
    last_size = None
    count = 0
    for page in pages:
        layout = page.layout(size)
        key = layout["width"], layout["height"]
        amount = page.objects + (page.groups if group else 0)
        if (mode == "individual" or key != last_size or count+amount > 1400
                or (decks and len(decks[-1]) >= 300)):
            decks.append([])
            count = 0
        decks[-1].append((page, layout))
        last_size = key
        count += amount
    return decks


def safe_stem(title):
    stem = re.sub(r"\.(?:html?|svgz?|pdf|jpe?g|png|webp|gif|tiff?|bmp)(?= · |$)", "", title, flags=re.I)
    return re.sub(r'[\\/:*?"<>|\x00-\x1f]+', "-", stem).strip(" .")[:76] or "Design"


def export_artwork(items, destination, replace=False, extension="svg"):
    if not items or not all(data for _,data in items):
        raise ValueError("Styled SVG needs HTML, SVG or SVGZ designs.")
    dest = Path(destination).expanduser().with_suffix(".zip" if len(items)>1 else "."+extension)
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        path = Path(tmp)/dest.name
        if len(items)==1:
            path.write_bytes(items[0][1])
        else:
            with ZipFile(path,"w",ZIP_DEFLATED) as out:
                for i,(title,data) in enumerate(items,1):
                    out.writestr(f"{i:02} - {safe_stem(title)}.{extension}",data)
        if replace:
            os.replace(path,dest)
        else:
            if dest.exists():
                raise FileExistsError(f"Choose a new name. File already exists at {dest}.")
            os.link(path,dest)
    return dest


class Converter:
    def __init__(self, svg_id=None, effects=True, source_fonts=False, scale=1):
        self.node = None
        self.svg_id = svg_id
        self.effects = effects
        self.source_fonts = source_fonts
        self.scale = scale
        self.variants = {}
        self.temp = tempfile.TemporaryDirectory(prefix="svgtocanva-")
        self.work = Path(self.temp.name)
        with ZipFile(io.BytesIO(base64.b64decode(BUNDLE))) as bundle:
            for name in ("runtime.mjs", "pdf-reader.mjs"):
                (self.work/name).write_bytes(bundle.read(name))

    def close(self):
        self.temp.cleanup()

    def run(self, **payload):
        if not self.node:
            self.node = find_node()
        result = subprocess.run([self.node, str(self.work/"runtime.mjs")], cwd=self.work,
                                input=json.dumps(payload, ensure_ascii=False).encode(),
                                capture_output=True, timeout=240)
        if result.returncode:
            err = result.stderr.decode("utf-8", "replace").strip()
            raise ValueError(err[-550:] or "The drawing could not be converted.")
        for line in reversed(result.stdout.splitlines()):
            if line.startswith(b"RESULT "):
                return json.loads(line[7:])
        raise ValueError("The converter returned no data.")

    def load(self, path, allow_svg_only=False, variant="canva", saved=None):
        path = Path(path).expanduser().resolve(strict=saved is None)
        ext = path.suffix.lower()
        key = uuid.uuid4().hex
        params = dict(id=key, title=path.name, file=str(path))
        if ext in ARTWORK:
            if saved:
                data,root,notes = saved.artwork,ET.fromstring(saved.artwork),list(saved.source_notes)
                params["title"] = saved.title
            else:
                data,root,notes = source_artwork(path,self.svg_id)
            effects_notes = []
            if variant in ("exact","layers"):
                drawing = picture_artwork(root,variant,effects_notes,self.scale)
            else:
                drawing = root
                if variant=="outlines":
                    for index,el in enumerate(e for e in drawing.iter() if tag_name(e)=="text"):
                        el.set("data-outline-index",str(index))
                if self.effects:
                    preserve_effects(drawing, effects_notes, movable=variant in ("canva","outlines"))
                if not self.source_fonts:
                    match_preview_fonts(drawing,effects_notes)
            params.update(kind="svg", tree=parse_svg(drawing),liveText=variant in ("canva","outlines"),
                          outlineArt=variant=="outlines")
            with contextlib.suppress(ImportError):
                from PIL import ImageColor
                params.update(colors=ImageColor.colormap)
        elif ext == ".pdf":
            params.update(kind="pdf")
        elif ext in FORMATS:
            from PIL import Image, ImageOps
            with Image.open(path) as original:
                if original.format in ("PNG", "JPEG") and original.getexif().get(274, 1) == 1 and not getattr(original, "is_animated", False):
                    mime = "jpeg" if original.format == "JPEG" else "png"
                    width, height = original.size
                    original.load()
                else:
                    picture = ImageOps.exif_transpose(original).convert("RGBA")
                    width, height = picture.size
                    temp = self.work/(key+".png")
                    picture.save(temp)
                    params["file"] = str(temp)
                    mime = "png"
                params.update(kind="image", width=width, height=height, mime=mime)
        else:
            raise ValueError("Choose HTML, SVG, SVGZ, PDF or an image file.")
        try:
            pages = [Page(**p) for p in self.run(action="import", **params)]
        except (ValueError,RuntimeError) as exc:
            if not allow_svg_only or ext not in ARTWORK:
                raise
            notes.append(f"Only Styled SVG is available. {exc}")
            pages = [Page(key,path.name,*dimensions(root),0,0,0,0,0,0,svg_only=True)]
        if ext in ARTWORK:
            pages[0].artwork = data
            pages[0].variant = variant
            pages[0].source_notes = notes
            pages[0].warnings[:0] = notes+effects_notes
            if variant=="outlines" and not pages[0].svg_only:
                compact_outlines(self.work/(key+".json"),pages[0])
        for p in pages:
            if p.objects > 1400:
                p.warnings.append("This page exceeds 1,400 objects. Canva may omit details.")
            if min(p.width, p.height) < 96 or max(p.width, p.height) > 5376:
                p.warnings.append("The page will be scaled to PowerPoint’s size range.")
        return pages

    def switch(self,page,variant):
        if not page.artwork or page.variant==variant:
            return page
        cache = self.variants.setdefault(page.id,{page.variant:page})
        if variant not in cache:
            # Reuse the captured source even when the input file has changed.
            other = self.load(self.work/"source.svg",variant=variant,saved=page)[0]
            cache[variant]=other
            self.variants[other.id]=cache
        return cache[variant]

    def reword(self,page,values):
        if len(values)!=len(page.lettering):
            raise ValueError("The heading list changed. Reopen Edit lettering.")
        source=ET.fromstring(page.artwork)
        fields=[e for e in source.iter() if tag_name(e)=="text"]
        changed=False
        for (old,indices),value in zip(page.lettering,values):
            if value==old:continue
            if not value.strip():raise ValueError("Enter a word or phrase for each heading.")
            for i in indices:
                fields[i].text=value
            changed=True
        if not changed:return page
        updated=copy.copy(page)
        updated.artwork=xml_bytes(source)
        return self.load(self.work/"source.svg",variant="outlines",saved=updated)[0]

    def preview(self, page):
        if page.artwork:
            return preview_bytes(ET.fromstring(page.artwork))
        return (self.work/(page.id+".svg")).read_bytes()

    def make_deck(self, entries, grouped):
        with tempfile.TemporaryDirectory(dir=self.work) as folder:
            self.run(action="export", destination=folder, pages=[layout for _, layout in entries], group=grouped)
            stream = io.BytesIO()
            total = 0
            with ZipFile(stream,"w",ZIP_DEFLATED,compresslevel=6) as archive:
                for path in sorted(Path(folder).rglob("*")):
                    if path.is_dir():
                        continue
                    name = path.relative_to(folder).as_posix()
                    if name.endswith((".xml", ".rels")):
                        node = ET.parse(path).getroot()
                        if name.startswith("ppt/slides/slide"):
                            total += len(node.findall(".//{*}sp")) + len(node.findall(".//{*}pic")) + len(node.findall(".//{*}cxnSp"))
                    archive.write(path, name)
            if total != sum(page.objects for page,_ in entries):
                raise ValueError("Layer counts changed during export. Check the input.")
        return stream.getvalue()

    def export(self, decks, destination, group=False, replace=False):
        if not decks:
            raise ValueError("Add at least one design.")
        destination = Path(destination).expanduser().with_suffix(".zip" if len(decks)>1 else ".pptx")
        if destination.exists() and not replace:
            raise FileExistsError(f"File already exists at {destination}. Choose another name.")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as f:
            temp = Path(f.name)
        try:
            if len(decks)==1:
                temp.write_bytes(self.make_deck(decks[0], group))
            else:
                with ZipFile(temp,"w") as out:
                    for i,deck in enumerate(decks, 1):
                        stem = safe_stem(deck[0][0].title)
                        out.writestr(f"{i:02d} - {stem}.pptx", self.make_deck(deck, group))
            if replace:
                os.replace(temp, destination)
            else:
                os.link(temp, destination)
            return destination
        finally:
            temp.unlink(missing_ok=True)

def gui(converter, initial=(), preferred=None):
    import gi
    gi.require_version("Gtk", "3.0")
    gi.require_version("Gdk", "3.0")
    gi.require_version("Rsvg", "2.0")
    from gi.repository import Gtk, Gdk, GLib, Gio, Rsvg, GdkPixbuf, Pango
    GLib.set_application_name(APP)
    if not Gtk.init_check()[0]:
        raise RuntimeError("No graphical display. Use the command-line mode with -o FILE.")

    css = Gtk.CssProvider()
    css.load_from_data(b"""
    #svgtocanva, #svgtocanva viewport, #svgtocanva list {background:#f9f9fc;color:#202132;}
    #svgtocanva #rail, #svgtocanva #rail viewport, #svgtocanva #rail list {background:#ffffff;}
    #svgtocanva #preview {background:#e9eaf2;}
    #svgtocanva #preview image {color:#6155db;}
    #svgtocanva #brand {font-size:19px;font-weight:800;color:#232036;}
    #svgtocanva #kicker {font-size:11px;letter-spacing:1.2px;font-weight:800;color:#767389;}
    #svgtocanva #headline {font-size:23px;font-weight:800;color:#222037;}
    #svgtocanva #hint {font-size:13px;color:#69677f;}
    #svgtocanva #warn {font-size:12px;color:#915416;}
    #svgtocanva label {color:#26253e;}
    #svgtocanva button {background:#fff;color:#302e45;border:1px solid #d9d9e4;box-shadow:none;
        border-radius:8px;padding:8px 12px;font-weight:600;text-shadow:none;}
    #svgtocanva button:hover {background:#f1effe;}
    #svgtocanva button:disabled {opacity:0.48;}
    #svgtocanva button#go {background:#5446cd;border-color:#5446cd;padding:11px 18px;}
    #svgtocanva button#go label {color:white;}
    #svgtocanva button#go:hover {background:#4236b4;}
    #svgtocanva row {padding:11px 12px;border-radius:8px;margin:2px 6px;}
    #svgtocanva row:selected {background:#eeeaff;}
    #svgtocanva row:selected label {color:#4c3abb;}
    #svgtocanva #stats {font-size:13px;font-weight:700;color:#493bb1;}
    #svgtocanva separator {background:#e1e0eb;min-height:1px;min-width:1px;}
    """)
    Gtk.StyleContext.add_provider_for_screen(Gdk.Screen.get_default(), css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
    V,H = Gtk.Orientation.VERTICAL,Gtk.Orientation.HORIZONTAL

    def box(orient=V, spacing=10, margin=0):
        b=Gtk.Box(orientation=orient,spacing=spacing)
        b.set_border_width(margin)
        return b

    def add(container, child, expand=False):
        container.pack_start(child, expand, True, 0)
        return child

    def label(text,name=None,wrap=False):
        obj=Gtk.Label(label=text,xalign=0)
        if name: obj.set_name(name)
        if wrap:
            obj.set_line_wrap(True)
            obj.set_max_width_chars(36)
            obj.set_line_wrap_mode(Pango.WrapMode.WORD_CHAR)
        return obj

    def button(title,callback,primary=False):
        b=Gtk.Button(label=title)
        if primary: b.set_name("go")
        b.connect("clicked",lambda *_:callback())
        return b

    def select(values):
        combo=Gtk.ComboBoxText()
        for key,title in values.items():combo.append(key,title)
        combo.set_active(0)
        return combo

    def line(orient=H):
        return Gtk.Separator(orientation=orient)

    class Window(Gtk.Window):
        def __init__(self):
            super().__init__(title=APP)
            self.set_name("svgtocanva")
            self.set_icon_name("x-office-presentation")
            display=self.get_display()
            monitor=display.get_primary_monitor() or display.get_monitor(0)
            height=monitor.get_workarea().height if monitor else 780
            self.set_default_size(1150,min(730,max(560,height-50)))
            self.set_position(Gtk.WindowPosition.CENTER)
            self.pages=[]
            self.busy=False
            self.pixbuf=None
            self.last=None
            self.connect("delete-event",self.quit)
            self.connect("destroy",lambda *_:Gtk.main_quit())
            self.connect("key-press-event",self.key)
            outer=box(spacing=0)
            self.add(outer)
            top=add(outer,box(H,12,10))
            add(top,label(f"◈   {APP}","brand"))
            add(top,label("   /   SVG to editable PPTX","hint"),True)
            add(top,button("How to use",self.help))
            self.live_button=add(top,button("Make live HTML copy",self.make_live))
            self.open_button=add(top,button("＋  Add files",self.choose,True))
            add(outer,line())

            self.body=add(outer,box(H,0),True)
            left=add(self.body,box(spacing=6))
            left.set_name("rail")
            left.set_size_request(226,-1)
            self.count=add(add(left,box(H,0,15)),label("PAGES   /   0","kicker"))
            scroll=add(left,Gtk.ScrolledWindow(),True)
            scroll.set_policy(Gtk.PolicyType.NEVER,Gtk.PolicyType.AUTOMATIC)
            self.rows=Gtk.ListBox()
            self.rows.connect("row-selected",lambda *_:self.refresh())
            scroll.add(self.rows)
            tools=add(left,box(H,5,10))
            self.up=add(tools,button("↑",lambda:self.move_page(-1)))
            self.down=add(tools,button("↓",lambda:self.move_page(1)))
            self.remove=add(tools,button("Remove",self.delete),True)
            add(self.body,line(V))
            middle=add(self.body,box(spacing=0),True)
            middle.set_size_request(305,280)
            self.stage=add(middle,Gtk.Overlay(),True)
            bg=Gtk.EventBox()
            bg.set_name("preview")
            self.stage.add(bg)
            self.image=Gtk.Image()
            bg.add(self.image)
            self.empty=box(spacing=12,margin=16)
            self.empty.set_valign(Gtk.Align.CENTER)
            self.empty.set_halign(Gtk.Align.CENTER)
            add(self.empty,Gtk.Image.new_from_icon_name("document-open-symbolic",Gtk.IconSize.DIALOG))
            for text,kind in [("Drop an SVG here","headline"),("Also accepts SVGZ, HTML, PDF and images","hint")]:
                lab=add(self.empty,label(text,kind))
                lab.set_xalign(.5)
            add(self.empty,button("Browse files",self.choose,True))
            self.stage.add_overlay(self.empty)
            self.stage.connect("size-allocate",lambda *_:self.resize_preview())
            info=add(middle,box(H,12,14))
            self.stats=add(info,label("Preview","stats"),True)
            self.px=add(info,label("","hint"))
            self.edit_button=add(info,button("Edit lettering…",self.edit_lettering))
            self.edit_button.set_no_show_all(True)
            self.copy_code=add(info,button("Copy SVG code",self.copy_svg))
            add(self.body,line(V))

            settings=add(self.body,box(spacing=6,margin=12))
            settings.set_size_request(245,-1)
            add(settings,label("EXPORT SETTINGS","kicker"))
            self.format=add(settings,select({"canva":"Edit in Canva · PPTX","outlines":"Canva + outlines · PPTX","pptx":"Vector shapes · PPTX","layers":"Picture layers · PPTX","svg":"Styled SVG","png":"One image · PNG","exact":"One image · PPTX"}))
            if preferred:self.format.set_active_id(preferred)
            self.format.connect("changed",lambda *_:self.change_format())
            add(settings,label("Page size"))
            self.size=add(settings,select({k:v[0] for k,v in SIZES.items()}))
            add(settings,label("Output"))
            self.mode=add(settings,select(MODES))
            self.group=add(settings,Gtk.CheckButton(label="Keep source groups"))
            for o,signal in [(self.mode,"changed"),(self.size,"changed"),(self.group,"toggled")]:
                o.connect(signal,lambda *_:self.options())
            add(settings,line())
            add(settings,label("IMPORT NOTES","kicker"))
            notes=add(settings,Gtk.ScrolledWindow(),True)
            notes.set_policy(Gtk.PolicyType.NEVER,Gtk.PolicyType.AUTOMATIC)
            notes.set_min_content_height(56)
            self.notes=label("","hint",True)
            self.notes.set_yalign(0)
            notes.add(self.notes)
            self.summary=add(settings,label("","hint",True))
            self.go=add(settings,button("Export PPTX",self.save,True))
            add(outer,line())
            bottom=add(outer,box(H,10,8))
            self.spinner=add(bottom,Gtk.Spinner())
            self.status=add(bottom,label("Ready  ·  Files stay on this computer.","hint"),True)
            self.status.set_ellipsize(Pango.EllipsizeMode.END)
            self.folder=add(bottom,button("Show export folder",self.show_folder))
            self.folder.set_sensitive(False)
            self.drag_dest_set(Gtk.DestDefaults.ALL,[],Gdk.DragAction.COPY)
            self.drag_dest_add_uri_targets()
            self.connect("drag-data-received",self.drop)
            self.show_all()
            self.refresh()

        def info(self,title,text,error=False):
            dialog=Gtk.MessageDialog(transient_for=self,modal=True,buttons=Gtk.ButtonsType.CLOSE,
                message_type=Gtk.MessageType.ERROR if error else Gtk.MessageType.INFO,text=title)
            dialog.format_secondary_text(text)
            dialog.run()
            dialog.destroy()

        def help(self):
            self.info(f"How to use {APP}",
                "1. Drop an SVG into the window. Choose Edit in Canva · PPTX, export it and import the presentation into Canva. Double-click a text box to change its words.\n\n"
                "2. Styled SVG saves vector artwork, gradients, outlines and filters. HTML uses the main inline SVG. Copy SVG code places the markup on your clipboard.\n\n"
                "3. For interactive designs, choose Make live HTML copy. Open the new file in your browser, make your edits and click Save styled SVG. Only open HTML you trust.\n\n"
                "4. Use Edit in Canva for live text, separate shapes and movable illustrations. Vector shapes keeps more paths. Picture layers turns lettering into graphics. One image flattens the page.\n\n"
                "5. Canva + outlines pairs each outlined heading with a removable outline graphic. Edit lettering redraws it before export. If you type different words in Canva, remove the old outline.\n\n"
                "Extract ZIP files before importing. PDF conversion is approximate. Photos remain picture layers.")

        def key(self,_,event):
            if self.busy:return False
            if event.state&Gdk.ModifierType.CONTROL_MASK:
                if event.keyval==Gdk.KEY_o:self.choose();return True
                if event.keyval==Gdk.KEY_c and self.copy_code.get_sensitive():self.copy_svg();return True
                if event.keyval==Gdk.KEY_s and self.pages:self.save();return True
            if event.keyval==Gdk.KEY_Delete and self.pages:self.delete();return True
            return False

        def copy_svg(self):
            i=self.index()
            if i<0 or not self.pages[i].artwork:return
            data=self.pages[i].artwork
            try:markup=data.decode("utf-8-sig")
            except UnicodeDecodeError:markup=ET.tostring(ET.fromstring(data),encoding="unicode")
            clipboard=Gtk.Clipboard.get(Gdk.SELECTION_CLIPBOARD)
            clipboard.set_text(markup,-1)
            clipboard.store()
            self.status.set_text("Copied the full styled SVG as text.")

        def make_live(self):
            dialog=Gtk.FileChooserDialog(title="Choose a trusted HTML design",transient_for=self,action=Gtk.FileChooserAction.OPEN)
            dialog.add_buttons("Cancel",Gtk.ResponseType.CANCEL,"Choose HTML",Gtk.ResponseType.OK)
            filt=Gtk.FileFilter()
            filt.set_name("HTML studio")
            for pat in ("*.html","*.htm","*.HTML","*.HTM"):filt.add_pattern(pat)
            dialog.add_filter(filt)
            src=Path(dialog.get_filename()) if dialog.run()==Gtk.ResponseType.OK else None
            dialog.destroy()
            if not src:return
            dialog=Gtk.FileChooserDialog(title="Save a separate live HTML copy",transient_for=self,action=Gtk.FileChooserAction.SAVE)
            dialog.add_buttons("Cancel",Gtk.ResponseType.CANCEL,"Save copy",Gtk.ResponseType.OK)
            dialog.set_current_folder(str(src.parent))
            dialog.set_current_name(src.stem+" - live.html")
            dest=Path(dialog.get_filename()) if dialog.run()==Gtk.ResponseType.OK else None
            dialog.destroy()
            if not dest:return
            def done(path):
                self.last=path
                self.folder.set_sensitive(True)
                self.status.set_text("Saved "+str(path))
                self.info("Live HTML copy saved","Open the new file in your browser. Edit the design, then click Save styled SVG at the lower left. The copy retains the original page’s scripts and links.")
            self.job("Making a live HTML copy…",lambda:live_copy(src,dest,converter.svg_id),done)

        def quit(self,*_):
            if self.busy:
                self.status.set_text("Finishing the current operation. You can close the window when it completes.")
            return self.busy

        def job(self,message,work,done):
            self.busy=True
            self.status.set_text(message)
            self.body.set_sensitive(False)
            self.open_button.set_sensitive(False)
            self.live_button.set_sensitive(False)
            self.spinner.start()
            def finish(value,error):
                self.busy=False
                self.body.set_sensitive(True)
                self.open_button.set_sensitive(True)
                self.live_button.set_sensitive(True)
                self.spinner.stop()
                if error:
                    self.status.set_text("Operation stopped")
                    self.info("Could not finish",error,True)
                else:done(value)
                return False
            def run():
                try:GLib.idle_add(finish,work(),None)
                except Exception as exc:GLib.idle_add(finish,None,str(exc))
            threading.Thread(target=run,daemon=True).start()

        def drop(self,widget,context,x,y,selection,info,time):
            paths=[Gio.File.new_for_uri(uri).get_path() for uri in selection.get_uris()]
            if not self.busy:self.load([p for p in paths if p])
            Gtk.drag_finish(context,True,False,time)

        def choose(self):
            dialog=Gtk.FileChooserDialog(title="Add artwork",transient_for=self,action=Gtk.FileChooserAction.OPEN)
            dialog.add_buttons("Cancel",Gtk.ResponseType.CANCEL,"Add",Gtk.ResponseType.OK)
            dialog.set_select_multiple(True)
            filt=Gtk.FileFilter()
            filt.set_name("Designs and images")
            for ext in FORMATS:
                filt.add_pattern("*"+ext)
                filt.add_pattern("*"+ext.upper())
            dialog.add_filter(filt)
            files=dialog.get_filenames() if dialog.run()==Gtk.ResponseType.OK else []
            dialog.destroy()
            if files:self.load(files)

        def load(self,paths):
            if not paths:return
            fmt=self.format.get_active_id()
            variant="canva" if fmt in ("png","svg") else fmt
            def work():
                results,skipped=[],[]
                for path in paths:
                    try:results.extend(converter.load(path,allow_svg_only=True,variant=variant))
                    except Exception as e:skipped.append(Path(path).name+" — "+str(e))
                return results,skipped
            def done(result):
                results,skipped=result
                selected=len(self.pages)
                self.pages.extend(results)
                if not all(p.artwork for p in self.pages) and fmt not in ("canva","pptx"):
                    self.format.set_active_id("canva")
                elif results and any(p.svg_only for p in results):
                    self.format.set_active_id("svg")
                self.rebuild(selected)
                self.status.set_text(f"Added {len(results)} pages   ·   Originals left unchanged")
                if skipped:self.info("Some files could not be read","\n".join(skipped[:7]),True)
            self.job("Reading designs…",work,done)

        def change_format(self):
            if getattr(self,"restoring",False):return
            fmt=self.format.get_active_id()
            if fmt in ("svg","png") or not any(p.artwork and p.variant!=fmt for p in self.pages):
                self.refresh()
                return
            selected=max(0,self.index())
            current=next(p.variant for p in self.pages if p.artwork and p.variant!=fmt)
            def work():
                try:return [converter.switch(p,fmt) for p in self.pages],None
                except Exception as exc:return None,str(exc)
            def done(result):
                pages,error=result
                if error:
                    self.restoring=True
                    self.format.set_active_id(current)
                    self.restoring=False
                    self.refresh()
                    self.info("Could not change format",error,True)
                    return
                self.pages=pages
                self.rebuild(selected)
                self.status.set_text("Ready  ·  "+self.format.get_active_text())
            self.job("Preparing "+self.format.get_active_text()+"…",work,done)

        def index(self):
            row=self.rows.get_selected_row()
            return row.get_index() if row else -1

        def rebuild(self,selected):
            self.rows.freeze_child_notify()
            for row in self.rows.get_children():self.rows.remove(row)
            for i,page in enumerate(self.pages):
                group=box(spacing=4)
                row=add(group,label(f"{i+1:02}    {page.title}"))
                row.set_max_width_chars(22);row.set_ellipsize(Pango.EllipsizeMode.MIDDLE)
                row.set_tooltip_text(page.title)
                add(group,label("       SVG only" if page.svg_only else f"       {page.objects} PPTX layer{'s' if page.objects!=1 else ''}","hint"))
                self.rows.add(group)
            self.rows.thaw_child_notify()
            self.rows.show_all()
            if self.pages:self.rows.select_row(self.rows.get_row_at_index(min(selected,len(self.pages)-1)))
            else:self.refresh()

        def move_page(self,step):
            i=self.index()
            j=i+step
            if 0<=i<len(self.pages) and 0<=j<len(self.pages):
                self.pages[j],self.pages[i]=self.pages[i],self.pages[j]
                self.rebuild(j)

        def delete(self):
            i=self.index()
            if i>=0:
                self.pages.pop(i)
                self.rebuild(i)

        def edit_lettering(self):
            index=self.index()
            if index<0:return
            page=self.pages[index]
            if not page.lettering:return
            dialog=Gtk.Dialog(title="Edit lettering",transient_for=self,modal=True)
            dialog.add_buttons("Cancel",Gtk.ResponseType.CANCEL,"Update outlines",Gtk.ResponseType.OK)
            dialog.set_default_size(440,min(550,190+60*len(page.lettering)))
            area=dialog.get_content_area()
            area.set_border_width(15)
            add(area,label("Change the heading and redraw its outline. The original file stays unchanged.",wrap=True))
            scroller=add(area,Gtk.ScrolledWindow(),True)
            scroller.set_policy(Gtk.PolicyType.NEVER,Gtk.PolicyType.AUTOMATIC)
            fields=box(spacing=10,margin=6)
            scroller.add(fields)
            entries=[]
            for word,_ in page.lettering:
                entry=add(fields,Gtk.Entry())
                entry.set_text(word)
                entries.append(entry)
            dialog.show_all()
            values=[entry.get_text() for entry in entries] if dialog.run()==Gtk.ResponseType.OK else None
            dialog.destroy()
            if values is None:return
            def done(updated):
                self.pages[index]=updated
                self.rebuild(index)
                self.status.set_text("Lettering updated. Export again to save your changes.")
            self.job("Redrawing lettering…",lambda:converter.reword(page,values),done)

        def refresh(self):
            i=self.index()
            active=0<=i<len(self.pages)
            self.edit_button.set_visible(bool(active and self.format.get_active_id()=="outlines" and self.pages[i].lettering))
            self.copy_code.set_sensitive(active and self.pages[i].artwork is not None)
            self.count.set_text("PAGES   /   "+str(len(self.pages)))
            self.empty.set_visible(not active)
            self.up.set_sensitive(i>0)
            self.down.set_sensitive(active and i<len(self.pages)-1)
            self.remove.set_sensitive(active)
            self.pixbuf=None
            self.preview_stamp=None
            self.image.clear()
            if active:
                page=self.pages[i]
                self.px.set_text(f"{page.width:.0f} × {page.height:.0f} px")
                fmt=self.format.get_active_id()
                styled=fmt in ("svg","png")
                if styled and page.artwork:
                    tags=[tag_name(el) for el in ET.fromstring(page.artwork).iter()]
                    self.stats.set_text(f"{tags.count('text')} text  ·  {tags.count('linearGradient')+tags.count('radialGradient')} gradients  ·  {tags.count('filter')} filters  ·  {tags.count('clipPath')} clips")
                else:
                    self.stats.set_text(f"{page.texts} text  ·  {page.shapes} shapes  ·  {page.gradients} gradients  ·  {page.images} images")
                notes=list(page.source_notes if styled else page.warnings)
                if fmt=="png" and page.artwork:
                    self.stats.set_text("One full-resolution PNG")
                    notes.insert(0,"Rendered with the preview fonts and effects. The PNG is a single image.")
                elif page.artwork and fmt=="outlines":
                    notes.insert(0,"Use Edit lettering before export to redraw the outline. In Canva, move the text and its outline together." if page.lettering else "Solid text outlines are separate graphics. Changing text in Canva does not redraw them.")
                elif page.artwork and fmt=="canva":
                    notes.insert(0,"Double-click text to edit it in Canva. Illustrations move independently. Text outlines and gradients can change on import.")
                elif page.artwork and fmt in ("pptx","svg"):
                    notes.insert(0,"Source preview. Fonts depend on what is installed locally." if styled else
                                 "Preview shows the source SVG. PPTX text, gradients and effects can look different.")
                if page.fonts:notes.append("Fonts\n"+", ".join(page.fonts))
                try:
                    handle=Rsvg.Handle.new_from_data(converter.preview(page))
                    with warnings.catch_warnings():
                        warnings.simplefilter("ignore")
                        self.pixbuf=handle.get_pixbuf()
                    self.resize_preview()
                except Exception:notes.append("No preview available. Verify this page in the exported file.")
                self.notes.set_text("\n\n".join(notes) or "Vector layers are ready for export.")
            else:
                self.px.set_text("")
                self.stats.set_text("Preview")
                self.notes.set_text("SVG preserves live text and artwork best. PDF conversion is approximate. Photos remain picture layers.")
            self.options()

        def resize_preview(self):
            if self.pixbuf is None:return
            w=self.pixbuf.get_width()
            h=self.pixbuf.get_height()
            tw,th=(w,h) if self.format.get_active_id() in ("svg","png") else SIZES[self.size.get_active_id()][1] or (w,h)
            fit=min(max(100,self.stage.get_allocated_width()-50)/tw,max(70,self.stage.get_allocated_height()-50)/th)
            fw,fh=max(1,round(tw*fit)),max(1,round(th*fit))
            stamp=(id(self.pixbuf),fw,fh)
            if getattr(self,"preview_stamp",None)==stamp:return
            self.preview_stamp=stamp
            scale=min(fw/w,fh/h)
            pw,ph=max(1,round(w*scale)),max(1,round(h*scale))
            dx,dy=(fw-pw)//2,(fh-ph)//2
            frame=GdkPixbuf.Pixbuf.new(GdkPixbuf.Colorspace.RGB,False,8,fw,fh)
            frame.fill(0xffffffff)
            self.pixbuf.composite(frame,dx,dy,pw,ph,dx,dy,scale,scale,GdkPixbuf.InterpType.BILINEAR,255)
            self.image.set_from_pixbuf(frame)

        def options(self):
            self.resize_preview()
            fmt=self.format.get_active_id()
            styled=fmt in ("svg","png")
            for control in (self.group,self.size,self.mode):
                control.set_sensitive(not styled)
            try:
                if styled:
                    if not all(p.artwork for p in self.pages):
                        raise ValueError("This format requires HTML, SVG or SVGZ files.")
                    n=len(self.pages)
                    self.summary.set_text("One image per design with the preview appearance." if fmt=="png" else "Original dimensions and SVG effects.")
                    self.go.set_label("Export ZIP" if n>1 else "Export "+fmt.upper())
                    self.go.set_sensitive(bool(n))
                    return
                if fmt in ("exact","layers","outlines") and any(not p.artwork for p in self.pages):
                    raise ValueError("Use Edit in Canva for PDFs and image files.")
                if any(p.svg_only for p in self.pages):
                    raise ValueError("Choose Styled SVG for this design.")
                self.decks=plan(self.pages,self.size.get_active_id(),self.mode.get_active_id(),self.group.get_active())
                n=len(self.decks)
                self.summary.set_text("Select designs to begin." if not n else
                    f"{len(self.pages)} page{'s' if len(self.pages)!=1 else ''} in one PPTX" if n==1 else f"{n} PPTX files in a ZIP. Pages are split by size, output setting or Canva’s import limit.")
                if n and fmt=="canva":
                    total=sum(p.texts for p in self.pages)
                    layers=sum(p.objects for p in self.pages)
                    self.summary.set_text(f"{total} editable text boxes · {layers} total layers" if total else
                                          "No live text found. Choose a source with editable text.")
                elif n and fmt=="outlines":
                    self.summary.set_text(f"{sum(p.texts for p in self.pages)} live text boxes. One graphic per outline.")
                elif n and fmt=="exact":
                    self.summary.set_text("One flat image per page. Text and objects cannot be edited separately.")
                elif n and fmt=="layers":
                    self.summary.set_text("Movable pictures. Text cannot be typed over.")
                self.go.set_label("Export ZIP" if n>1 else "Export editable PPTX" if fmt=="canva" else "Export flat PPTX" if fmt=="exact" else "Export PPTX")
                self.go.set_sensitive(bool(n))
            except ValueError as exc:
                self.go.set_sensitive(False)
                self.summary.set_text(str(exc))

        def save(self):
            if not self.go.get_sensitive():return
            dialog=Gtk.FileChooserDialog(title="Save for Canva",transient_for=self,action=Gtk.FileChooserAction.SAVE)
            dialog.add_buttons("Cancel",Gtk.ResponseType.CANCEL,"Export",Gtk.ResponseType.OK)
            dialog.set_do_overwrite_confirmation(True)
            stem=safe_stem(self.pages[0].title) if len(self.pages)==1 else "Canva designs"
            fmt=self.format.get_active_id()
            styled=fmt in ("svg","png")
            ext=(".zip" if len(self.pages)>1 else "."+fmt) if styled else (".zip" if len(self.decks)>1 else ".pptx")
            stem+={"canva":" - Edit in Canva","outlines":" - Clean outlines","svg":" - styled","png":" - flat","layers":" - pictures","exact":" - flat","pptx":" - vectors"}.get(fmt,"")
            dialog.set_current_name(stem+ext)
            if desktop().is_dir():dialog.set_current_folder(str(desktop()))
            path=Path(dialog.get_filename()) if dialog.run()==Gtk.ResponseType.OK else None
            dialog.destroy()
            if path is None:return
            dest=path.with_suffix(ext)
            group=self.group.get_active()
            def finished(result):
                self.last=result
                self.folder.set_sensitive(True)
                self.status.set_text("Saved "+str(result)+("   ·   Extract the ZIP before importing." if ext==".zip" else ""))
            replace=path==dest and path.exists()
            if fmt=="png":
                self.job("Rendering PNG…",lambda:export_artwork([(p.title,png_artwork(p.artwork,converter.scale)) for p in self.pages],dest,replace,"png"),finished)
            elif styled:
                self.job("Saving SVG artwork…",lambda:export_artwork([(p.title,p.artwork) for p in self.pages],dest,replace),finished)
            else:
                self.job("Writing editable layers…",lambda:converter.export(self.decks,dest,group,replace=replace),finished)

        def show_folder(self):
            if self.last:Gio.AppInfo.launch_default_for_uri(self.last.parent.as_uri(),None)

    window=Window()
    if initial:window.load(initial)
    Gtk.main()


def main():
    parser = argparse.ArgumentParser(description=f"{APP} converts SVG artwork into editable PPTX files for Canva.")
    parser.add_argument("files",nargs="*",help="HTML, SVG, SVGZ, PDF or image files")
    parser.add_argument("-o","--output",type=Path,help="Write a PNG, SVG, PPTX, ZIP or live HTML copy without opening the window")
    parser.add_argument("--format",choices=("canva","outlines","svg","png","pptx","exact","layers"),help="Use canva for live text (default), outlines for live text with separate outline graphics, pptx for vector shapes, layers for movable pictures or exact for one flat picture.")
    parser.add_argument("--scale",type=int,choices=(1,2,3,4),default=1,help="Render PNG or picture-based slides at a higher resolution")
    parser.add_argument("--source-fonts",action="store_true",help="Use SVG font names in editable PPTX even when the local preview substitutes them")
    parser.add_argument("--svg-id",help="Pick a specific inline SVG from HTML by ID")
    parser.add_argument("--all-shapes",action="store_true",help="Keep original editable shapes in PPTX, omitting unsupported effect layers")
    parser.add_argument("--size",choices=list(SIZES),default="original",help="Fit artwork without stretching")
    parser.add_argument("--individual",action="store_true",help="Export one PPTX per page")
    parser.add_argument("--group",action="store_true",help="Keep SVG groups together")
    parser.add_argument("--install",action="store_true",help="Install the app and included release files on the Desktop and exit")
    parser.add_argument("--check",action="store_true",help="Check local dependencies and report their versions")
    parser.add_argument("--license",action="store_true",help="Show third-party notices")
    args=parser.parse_args()
    if args.install:
        print("Installed",install())
        return
    if args.license:
        with ZipFile(io.BytesIO(base64.b64decode(BUNDLE))) as data:
            print(data.read("NOTICE.txt").decode())
        return
    if args.check:
        print(APP)
        print("Python",sys.version.split()[0])
        print("Node.js",subprocess.check_output([find_node(),"-v"],text=True).strip())
        from PIL import Image
        import gi
        gi.require_version("Gtk","3.0")
        gi.require_version("Rsvg","2.0")
        from gi.repository import Gtk, Rsvg
        print(f"GTK {Gtk.MAJOR_VERSION}.{Gtk.MINOR_VERSION}, librsvg {Rsvg.MAJOR_VERSION}.{Rsvg.MINOR_VERSION}, Pillow {Image.__version__}")
        import bs4,html5lib
        print(f"HTML support · Beautiful Soup {bs4.__version__}, html5lib {html5lib.__version__}")
        return
    if args.output and not args.files:
        parser.error("Choose one or more input files with -o.")
    if args.output and args.output.suffix.lower() in (".html",".htm") and not args.format:
        if len(args.files)!=1:
            parser.error("A live HTML copy needs one HTML file.")
        print("Saved",live_copy(args.files[0],args.output,args.svg_id))
        print("Open this trusted HTML copy in your browser, edit the design and click Save styled SVG.")
        return
    if not args.output and not args.files and Path(__file__).resolve().parent not in (desktop().resolve(),desktop().resolve()/APP):
        # The first interactive run also places a standalone copy on the Desktop.
        try:print("Desktop copy:", install())
        except OSError as exc:print("Desktop copy skipped:",exc,file=sys.stderr)
    if args.output and not args.format and args.output.suffix.lower() in (".svg",".png"):
        args.format=args.output.suffix.lower()[1:]
    if args.output and args.format in ("svg","png"):
        if args.size!="original" or args.group or args.individual or args.all_shapes:
            parser.error("Sizing, grouping and shape options apply only to PPTX.")
        items=[]
        for name in args.files:
            path=Path(name).expanduser()
            if path.suffix.lower() not in ARTWORK:
                parser.error("Choose HTML, SVG or SVGZ input.")
            data,root,notes=source_artwork(path,args.svg_id)
            for note in notes:
                print("Note:",note,file=sys.stderr)
            items.append((path.name,png_artwork(data,args.scale) if args.format=="png" else data))
        print("Saved",export_artwork(items,args.output,extension=args.format))
        return
    if args.all_shapes or args.source_fonts:
        if args.format and args.format!="pptx":
            parser.error("--all-shapes and --source-fonts require editable PPTX.")
        args.format="pptx"
    if args.output and args.format in ("exact","layers","outlines") and any(Path(f).suffix.lower() not in ARTWORK for f in args.files):
        parser.error("This export format requires SVG, SVGZ or HTML files.")
    with contextlib.closing(Converter(args.svg_id,not args.all_shapes,args.source_fonts,args.scale)) as converter:
        if not args.output:
            gui(converter,args.files,args.format)
            return
        pages=[]
        for file in args.files:
            pages.extend(converter.load(file,variant=args.format or "canva"))
        for page in pages:
            print(f"{page.title} — {page.texts} text, {page.shapes} shapes, {page.gradients} gradients, {page.images} pictures")
        for note in dict.fromkeys(note for p in pages for note in p.warnings):
            print("Note:",note,file=sys.stderr)
        decks=plan(pages,args.size,"individual" if args.individual else "auto",args.group)
        dest=converter.export(decks,args.output,args.group)
        print(f"Saved {dest}   ({len(pages)} pages in {len(decks)} presentations)")


# Offline engine archive. Use --license for bundled third-party notices.
BUNDLE = b"""__BUNDLE__"""

if __name__ == "__main__":
    try:main()
    except KeyboardInterrupt:raise SystemExit(130)
    except Exception as exc:
        print(f"{APP} — {exc}",file=sys.stderr)
        raise SystemExit(1)
