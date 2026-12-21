# SVGtoCanva

**Turn an SVG into a PowerPoint file you can edit in Canva.** Change a headline, recolor a shape or move an illustration without rebuilding the design. SVGtoCanva runs locally and turns the SVG's text and paths into separate objects in a `.pptx` file. You choose when to upload that file to Canva.

![Paper Garden open in Canva with the Paper headline selected and the text editing toolbar visible](demo/canva-editor.png)

*The word “Paper” is selected in Canva. The PPTX uses Liberation Serif, while Canva shows Liberation Sans here. If the lines overlap, move “Garden” down or reduce the headline size.*

## Try the Paper Garden demo

[Editable PowerPoint file](demo/paper-garden.pptx) · [Original SVG](demo/paper-garden.svg)

| Original SVG | After editing the exported slide |
| --- | --- |
| ![Paper Garden invitation for Sunday at 10 AM with a blue vase](demo/paper-garden.svg) | ![The same invitation for Friday at 3 PM with a pink vase and a moved blue star](demo/edited.png) |

This original workshop invitation exports as **6 text boxes and 27 shapes**. There are no flat pictures on the slide. The preview on the right was rendered from an edited copy of the PPTX in LibreOffice.

1. Download the PPTX above and import it into Canva as a presentation.
2. Double-click **Sunday, 10 AM** and type **Friday, 3 PM**.
3. Select the blue vase and change its fill to pink. Its cream stripes are separate shapes.
4. Drag the small blue star from the right of the vase to the space beside the time.

The demo is optional. The app opens with an empty workspace.

## Convert your own design

On Linux, use Python 3.10 or later and Node.js 22.15 or later. The desktop app also uses GTK 3, PyGObject, librsvg and Pillow. HTML input uses Beautiful Soup and html5lib. The JavaScript converter and PDF reader are included in `SVGtoCanva.py`.

On Ubuntu or Debian with a compatible Node.js installed, you can install the desktop dependencies with the following command.

```sh
sudo apt install python3-gi python3-gi-cairo gir1.2-gtk-3.0 gir1.2-rsvg-2.0 python3-pil python3-bs4 python3-html5lib
```

From the project folder, check the dependencies and launch the app.

```sh
python3 SVGtoCanva.py --check
python3 SVGtoCanva.py
```

1. Drop an SVG into the window or click **Add files**. SVGZ and HTML files with inline SVG also work.
2. Keep **Edit in Canva · PPTX** selected. Check the text and shape counts below the preview. Leave **Keep source groups** off to select objects individually.
3. Click **Export editable PPTX**. If you get a ZIP, extract the presentations first.
4. Import the PPTX into Canva. Check the fonts and spacing before sharing your design.

Launching the project without arguments also installs a copy on your Desktop. Run `python3 SVGtoCanva.py --install` to install without opening the window. You can take the standalone `SVGtoCanva.py` file to another computer with the same dependencies.

## What stays editable?

- **Text** stays editable when the SVG contains real `<text>` elements. If the text count is zero, check whether the original editor converted letters to paths. Export again with live text when possible.
- **Shapes and paths** become individual PowerPoint objects where supported. Keep source groups together if you want to move a whole illustration.
- **Photos and complex effects** can become picture layers. A scan or a single embedded picture does not contain editable text. Fonts, gradients, masks, clipping and shadows can look different after import.
- **PDFs and images** are also accepted. PDF reconstruction is approximate. GIF and TIFF input uses the first frame.

### Choose an export format

| Format | When to use it |
| --- | --- |
| Edit in Canva · PPTX | Change text, fills and object positions. This is the default. |
| Canva + outlines · PPTX | Keep a removable outline behind an editable heading. Use **Edit lettering…** before export to redraw the outline. Typing in Canva leaves the old outline in place. |
| Vector shapes · PPTX | Edit more individual paths. Some visual effects may change. |
| Picture layers · PPTX | Move separate picture layers with the lettering baked in. |
| Styled SVG | Save vector markup with its styles, or use **Copy SVG code** for the selected page. |
| One image · PNG or PPTX | Preserve the appearance as one flat picture. |

For interactive HTML, **Make live HTML copy** adds a **Save styled SVG** button to a separate copy. Open only HTML you trust, since the browser runs the original scripts. Direct HTML conversion reads the saved markup without running those scripts.

## Command line

Generate a fresh copy of the demo without opening the app.

```sh
python3 SVGtoCanva.py demo/paper-garden.svg -o my-invitation.pptx
```

Other examples use your own files. Choose a new output name each time.

```sh
python3 SVGtoCanva.py design.svg --format outlines -o headings.pptx
python3 SVGtoCanva.py design.svg --all-shapes -o vectors.pptx
python3 SVGtoCanva.py poster.html --svg-id artwork -o poster.svg
python3 SVGtoCanva.py design.svg --scale 3 -o preview.png
python3 SVGtoCanva.py page*.svg --size wide --group -o slides.pptx
python3 SVGtoCanva.py deck.pdf --individual -o pages.zip
python3 SVGtoCanva.py --help
```

Use `--source-fonts` to retain original font names in vector mode. Large decks split by page size, slide count and object count. A page with more than 1,400 objects stays intact and triggers a warning.

## Build and test

The ready-to-run application needs no build step. To rebuild both Python entry points from `src/`, supply the Mozilla PDF.js **6.4.299** worker, or omit its path to use the default VS Code installation. The builder reads the Apache 2.0 notice from `/usr/share/common-licenses/Apache-2.0`.

```sh
python3 src/build.py /path/to/pdf.worker.min.mjs
python3 -B src/test_svgtocanva.py
python3 SVGtoCanva.py --license
```

SVGtoCanva is an independent converter. It does not connect to your Canva account.
