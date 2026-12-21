"""Run after build.py with python3 -B src/test_svgtocanva.py."""
import contextlib
import gzip
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile
import xml.etree.ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import SVGtoCanva as app

HTML = """<!doctype html><meta charset="utf-8">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=One&amp;family=Two">
<style>
:root { --white: #fff; --accent: #654321; }
body {font-family: 'My Font'; color: var(--white); background: blue}
.cover > svg .headline {fill: url(#g); stroke: var(--accent); stroke-width: 5;}
.cls { stroke: red; }
#cover .headline {stroke-width: 4 !important}
#cover stop:first-child {stop-color: var(--accent);}
</style>
<button><svg id="icon" viewBox="0 0 18 18"><path d="M0 0L4 4"/></svg></button>
<div class="cover"><svg id="cover" width="100%" height="100%" viewBox="0 0 800 600">
<defs>
 <linearGradient id="g"><stop offset="0"/><stop offset="100%" stop-color="#FFF"/></linearGradient>
 <clipPath id="mask"><circle r="50"/></clipPath>
 <filter id="shadow"><feDropShadow dx="2" dy="4" stdDeviation="2"/></filter>
</defs>
<g transform="translate(4 2)" opacity=".8">
<text class="headline cls" x="100" y="180" font-size="40" style="stroke-width:9;paint-order:stroke fill">My SVG &amp; stuff</text>
<circle cx="250" cy="270" r="100" fill="var(--accent)" filter="url(#shadow)"/>
<g transform="translate(180 90) rotate(15)" clip-path="url(#mask)"><rect x="-120" y="-80" width="240" height="160"/></g>
</g></svg></div>
<script>throw Error("This should not execute during conversion.")</script>"""


class TestArtwork(unittest.TestCase):
    def setUp(self):
        context = tempfile.TemporaryDirectory()
        self.addCleanup(context.cleanup)
        self.folder = Path(context.name)
        self.path = self.folder/"studio.html"
        self.path.write_text(HTML)

    def test_html(self):
        data,r,_ = app.source_artwork(self.path)
        self.assertEqual((r.get("id"),app.dimensions(r)),("cover",(800,600)))
        self.assertEqual(r.find(".//{*}text").text,"My SVG & stuff")
        self.assertIn("stroke:#654321",r.find(".//{*}text").get("style"))
        self.assertIn("stroke-width:4 !important",r.find(".//{*}text").get("style"))
        self.assertIn("stop-color:#654321",r.find(".//{*}stop").get("style"))
        self.assertIn("color:#fff",r.get("style"))
        self.assertIn("font-family:'My Font'",r.get("style"))
        self.assertIn("family=One&family=Two",r.find("{*}style").text)
        self.assertIsNotNone(r.find(".//{*}feDropShadow"))
        self.assertNotIn(b"button",data)
        self.assertNotIn(b"<script",data)
        self.assertEqual(app.source_artwork(self.path,"icon")[1].get("id"),"icon")
        with self.assertRaises(ValueError):
            app.source_artwork(self.path,"absent")

    def test_original_bytes_and_zip(self):
        raw = app.source_artwork(self.path)[0]
        source = self.folder/"vector.svgz"
        source.write_bytes(gzip.compress(raw))
        self.assertEqual(app.source_artwork(source)[0],raw)
        items = [("A.svg",raw),("B.html",raw)]
        dst = app.export_artwork(items,self.folder/"art.zip")
        with ZipFile(dst) as z:
            self.assertEqual(z.read("02 - B.svg"),raw)
        with self.assertRaises(FileExistsError):
            app.export_artwork(items,dst)
        self.assertEqual(self.path.read_text(),HTML)

    def test_live(self):
        out = app.live_copy(self.path,self.folder/"live.html","cover")
        self.assertIn('data-svg-id="cover"',out.read_text())
        self.assertIn('Save styled SVG',out.read_text())
        self.assertIn('id="svgtocanva-live-script"',out.read_text())
        with self.assertRaises(ValueError):
            app.live_copy(out, self.folder/"duplicate.html")
        with self.assertRaises(FileExistsError):
            app.live_copy(self.path,self.path)
        self.assertEqual(self.path.read_text(),HTML)

    def test_pptx(self):
        with contextlib.closing(app.Converter()) as converter:
            pages = converter.load(self.path,variant="pptx")
            page = pages[0]
            self.assertEqual((page.texts,page.images,page.gradients),(2,2,1))
            self.assertIsNotNone(ET.fromstring(converter.preview(page)).find(".//{*}clipPath"))
            output = converter.export(app.plan(pages),self.folder/"art.pptx")
            with ZipFile(output) as z:
                r = ET.fromstring(z.read("ppt/slides/slide1.xml"))
                self.assertEqual(len(r.findall(".//{*}prstTxWarp")),2)
                self.assertEqual(len(r.findall(".//{*}pic")),2)
                self.assertIsNotNone(r.find(".//{*}rPr/{*}ln"))
                self.assertIsNotNone(r.find(".//{*}rPr/{*}gradFill"))
                self.assertEqual(len(r.findall(".//{*}t")),2)
        with contextlib.closing(app.Converter(effects=False)) as converter:
            self.assertEqual(converter.load(self.path)[0].images,0)

    def test_no_scripts(self):
        p = self.folder/"test.svg"
        p.write_text('<svg xmlns="http://www.w3.org/2000/svg"><script>bad()</script><text onclick="bad()">Hi</text></svg>')
        self.assertNotIn(b"bad()",app.source_artwork(p)[0])

    def test_picture_modes(self):
        # A shared group opacity must apply to its children together.
        self.path.write_text(HTML.replace("</defs>",'</defs><rect width="800" height="600" fill="white"/>'))
        with contextlib.closing(app.Converter()) as converter:
            page = converter.load(self.path,variant="exact")[0]
            self.assertEqual((page.images,page.texts,page.objects),(1,0,1))
            output = converter.export(app.plan([page]),self.folder/"exact.pptx")
            with ZipFile(output) as z:
                self.assertEqual(z.read("ppt/media/image1.png"),app.png_artwork(page.artwork))
            layers = converter.switch(page,"layers")
            self.assertEqual(layers.images,2)
            self.assertEqual(layers.texts,0)
            self.assertIs(converter.switch(layers,"exact"),page)
            self.assertGreater(converter.switch(page,"pptx").texts,0)
            self.assertEqual(page.artwork,layers.artwork)

    def test_canva_default_keeps_real_text_and_separate_illustrations(self):
        sample=self.folder/"tickets.svg"
        sample.write_text("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 400">
          <defs>
            <linearGradient id="sun"><stop stop-color="#a01035"/><stop offset="1" stop-color="#ffd45f"/></linearGradient>
            <filter id="lift"><feDropShadow dx="1" dy="3" stdDeviation="2"/></filter>
          </defs>
          <rect width="760" height="400" fill="url(#sun)"/>
          <g filter="url(#lift)"><circle cx="40" cy="40" r="25"/><path d="M30 30h20v20H30Z" fill="red"/></g>
          <g transform="translate(130 60)" filter="url(#lift)">
            <rect width="80" height="65" fill="blue"/><circle r="8" cx="25" cy="25" fill="white"/>
          </g>
          <g transform="translate(300 100)" filter="url(#lift)" font-size="42">
            <text y="4" fill="#141414" stroke="#141414" stroke-width="6">ADMIT ONE</text>
            <text stroke="white" stroke-width="4" paint-order="stroke fill" fill="url(#sun)">ADMIT ONE</text>
          </g>
          <text x="50" y="210">Seat</text><text x="50" y="270">Seat</text>
          <text x="100" y="330"><tspan fill="red">Row</tspan> <tspan fill="blue">B</tspan></text>
        </svg>""")
        with contextlib.closing(app.Converter()) as converter:
            page=converter.load(sample)[0]
            self.assertEqual((page.variant,page.images,page.texts,page.shapes),("canva",2,4,1))
            output=converter.export(app.plan([page]),self.folder/"tickets.pptx")
            with ZipFile(output) as z:
                slide=ET.fromstring(z.read("ppt/slides/slide1.xml"))
                self.assertEqual(len(slide.findall(".//{*}pic")),2)
                self.assertEqual(len(slide.findall(".//{*}txBody")),4)
                self.assertFalse(slide.findall(".//{*}grpSp"))
                self.assertFalse(slide.findall(".//{*}prstTxWarp"))
                values=[n.text for n in slide.findall(".//{*}t")]
                self.assertEqual(values.count("ADMIT ONE"),1)
                self.assertEqual(values.count("Seat"),2)
                self.assertTrue(slide.findall(".//{*}gradFill"))

    def test_canva_plain_and_html(self):
        with contextlib.closing(app.Converter()) as converter:
            page=converter.load(self.path)[0]
            self.assertEqual((page.texts,page.images,page.shapes),(1,2,1))
            self.assertIs(converter.switch(converter.switch(page,"exact"),"canva"),page)
            file=self.folder/"simple.svg"
            file.write_text("""<svg xmlns="http://www.w3.org/2000/svg" width="520" height="310">
                <defs><g id="symbol-a"><circle r="15" fill="green"/></g></defs>
                <use href="#symbol-a" x="30" y="30"/><use href="#symbol-a" x="90" y="30"/>
                <g><text x="40" y="90">Open</text><text x="40" y="150">Close</text></g>
            </svg>""")
            plain=converter.load(file)[0]
            self.assertEqual((plain.texts,plain.images,plain.shapes),(2,0,2))

    def test_outline_mode_survives_without_office_effects(self):
        from PIL import Image
        file=self.folder/"type.svg"
        file.write_text("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 300">
          <g transform="translate(20 55)" font-size="40">
            <text fill="#111" stroke="#111" stroke-width="9" y="5">PORT</text>
            <text fill="#246" stroke="white" stroke-width="6" paint-order="stroke fill">PORT</text>
          </g>
          <text x="60" y="105" style="fill:red;stroke:#FA0;stroke-width:5">NEXT</text>
          <text x="50" y="170">A caption</text>
        </svg>""")
        with contextlib.closing(app.Converter()) as converter:
            normal=converter.load(file)[0]
            page=converter.switch(normal,"outlines")
            self.assertEqual((page.texts,page.images,page.objects),(3,2,5))
            self.assertEqual(page.lettering,[("PORT",(1,0)),("NEXT",(2,))])
            dest=converter.export(app.plan([page]),self.folder/"out.pptx")
            with ZipFile(dest) as z:
                r=ET.fromstring(z.read("ppt/slides/slide1.xml"))
                groups=r.findall(".//{*}grpSp")
                self.assertEqual(len(groups),2)
                self.assertEqual([n.text for n in r.findall(".//{*}t")],["PORT","NEXT","A caption"])
                edges=[]
                for index,(group,word,ink) in enumerate(zip(groups,("PORT","NEXT"),("FFFFFF","FFAA00")),1):
                    self.assertFalse(group.findall(".//{*}effectLst"))
                    self.assertEqual(len(group.findall("{*}pic")),1)
                    self.assertEqual(len(group.findall("{*}sp")),1)
                    self.assertEqual([t.text for t in group.findall("{*}sp/{*}txBody//{*}t")],[word])
                    edges.append(z.read(f"ppt/media/image{index}.png"))
                    with Image.open(io.BytesIO(edges[-1])) as img:
                        pixels=img.convert("RGBA")
                        self.assertEqual(pixels.getchannel("A").getextrema(),(0,255))
                        colors={color for count,color in pixels.getcolors(pixels.width*pixels.height)}
                        self.assertIn(tuple(bytes.fromhex(ink+"FF")),colors)
                        if index==1:
                            self.assertIn((17,17,17,255),colors)
            changed=converter.reword(page,["HARBOR","END"])
            self.assertEqual([e.text for e in ET.fromstring(changed.artwork).findall(".//{*}text")],
                             ["HARBOR","HARBOR","END","A caption"])
            self.assertEqual(page.artwork,file.read_bytes())
            dest=converter.export(app.plan([changed]),self.folder/"revision.pptx")
            with ZipFile(dest) as z:
                r=ET.fromstring(z.read("ppt/slides/slide1.xml"))
                self.assertEqual([n.text for n in r.findall(".//{*}t")],["HARBOR","END","A caption"])
                for index,old in enumerate(edges,1):
                    self.assertNotEqual(z.read(f"ppt/media/image{index}.png"),old)
            self.assertEqual(normal.texts,3)
            self.assertIs(converter.switch(page,"canva"),normal)

    def test_reword_only_selected_heading(self):
        file=self.folder/"dates.svg"
        file.write_text("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 300 400">
          <g stroke="#fff" stroke-width="3" font-size="30" transform="rotate(5)">
            <text x="10" y="45">2026</text>
            <text x="10" y="145">2026</text>
          </g>
          <text x="10" y="245">2026</text>
        </svg>""")
        with contextlib.closing(app.Converter()) as converter:
            page=converter.load(file,variant="outlines")[0]
            self.assertEqual((page.texts,page.images),(3,2))
            changed=converter.reword(page,["2030","2026"])
            self.assertEqual([e.text for e in ET.fromstring(changed.artwork).findall(".//{*}text")],
                             ["2030","2026","2026"])
            self.assertEqual(converter.switch(changed,"canva").images,0)

    def test_font_mapping(self):
        root=ET.fromstring("""<svg><text font-family="'Graduate', Georgia, serif">Title</text></svg>""")
        notes=[]
        with patch.object(app.shutil,"which",return_value="/usr/bin/fc-match"), \
             patch.object(app.subprocess,"check_output",return_value="Noto Serif"):
            app.match_preview_fonts(root,notes)
        self.assertEqual(root[0].get("font-family"),"Noto Serif")
        self.assertTrue(any("Graduate" in n for n in notes))

    def test_empty_fields_stay_empty(self):
        root = ET.fromstring('<svg><text id="recipient-name"/><text id="winner-name-text"/></svg>')
        self.assertEqual([node[2] for node in app.parse_svg(root)[2]], [[], []])

    def test_demo_is_native_text_and_shapes(self):
        folder = Path(app.__file__).parent/"demo"
        svg = folder/"paper-garden.svg"
        with contextlib.closing(app.Converter()) as converter:
            pages = converter.load(svg)
            self.assertEqual(len(pages), 1)
            page = pages[0]
            self.assertEqual((page.texts, page.shapes, page.images), (6, 27, 0))
            deck = converter.export(app.plan(pages), self.folder/"garden.pptx")
        for path in (deck, svg.with_suffix(".pptx")):
            with self.subTest(path=path), ZipFile(path) as z:
                theme = ET.fromstring(z.read("ppt/theme/theme1.xml"))
                self.assertEqual(theme.get("name"), "SVGtoCanva")
                slide = ET.fromstring(z.read("ppt/slides/slide1.xml"))
                self.assertFalse(slide.findall(".//{*}pic"))
                self.assertFalse(slide.findall(".//{*}grpSp"))
                objects = {s.find(".//{*}cNvPr").get("name"): s for s in slide.findall(".//{*}sp")}
                self.assertEqual(len(objects), 33)
                self.assertEqual(len(slide.findall(".//{*}txBody")), 6)
                self.assertEqual(objects["time"].find(".//{*}t").text, "Sunday, 10 AM")
                self.assertEqual(objects["vase"].find(".//{*}srgbClr").get("val"), "3046CE")
                self.assertIn("small-sparkle", objects)

    def test_desktop_preserves_edits(self):
        with patch.object(app,"desktop",return_value=self.folder):
            target = app.install()
            self.assertEqual(target, self.folder/"SVGtoCanva.py")
            release = self.folder/"SVGtoCanva"
            self.assertEqual({f.name for f in release.iterdir()},
                             {"SVGtoCanva.py", "src", "README.md", "demo"})
            self.assertEqual({f.name for f in (release/"demo").iterdir()},
                             {"paper-garden.svg", "paper-garden.pptx", "edited.png", "canva-editor.png"})
            self.assertEqual(target, app.install())
            self.assertEqual(target.read_bytes(),Path(app.__file__).read_bytes())
            target.write_text("Custom app")
            with self.assertRaises(FileExistsError):
                app.install()
            self.assertEqual(target.read_text(),"Custom app")


if __name__=="__main__":
    unittest.main()
