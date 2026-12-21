"""Build SVGtoCanva.py and its standalone copy from the local sources."""
import base64
from io import BytesIO
from pathlib import Path
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

folder = Path(__file__).resolve().parent
root = folder.parent
worker = (Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path("/usr/share/code/resources/app/extensions/pdf-preview/preview-out/pdfjs/pdf.worker.min.mjs"))
pdfjs = worker.read_text(encoding="utf-8")
if "6.4.299" not in pdfjs:
    raise ValueError("The bridge requires Mozilla PDF.js worker version 6.4.299")
license_text = Path("/usr/share/common-licenses/Apache-2.0").read_text(encoding="utf-8")


def src(name):
    return (folder/name).read_text(encoding="utf-8")


runtime = "\n".join(src(n) for n in ("paths.js", "pptx.js", "design.js", "svg.js", "pdf.js", "runtime.mjs"))
pdf_reader = "\n".join([src("pdf-shims.js"), pdfjs, src("pdf-bridge.js")])
notice = ("Mozilla PDF.js worker 6.4.299 · Copyright 2024 Mozilla Foundation\n"
          "https://github.com/mozilla/pdf.js\n"
          "This distribution adds local compatibility shims and an offline page extraction bridge.\n\n"
          + license_text)
buf = BytesIO()
with ZipFile(buf, "w") as archive:
    # Fixed member timestamps make identical rebuilds byte-for-byte reproducible.
    for name, data in (("runtime.mjs", runtime), ("pdf-reader.mjs", pdf_reader), ("NOTICE.txt", notice)):
        archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED, compresslevel=9)

template = src("app.py").replace("# INCLUDE_ARTWORK", src("artwork.py"))
template = template.replace("# INCLUDE_LIVE", "LIVE_SCRIPT = " + repr(src("live.js")))
script = template.replace("__BUNDLE__", "\n" + base64.encodebytes(buf.getvalue()).decode("ascii"))
for target in (root, root/"Standalone"):
    target.mkdir(exist_ok=True)
    output = target/"SVGtoCanva.py"
    output.write_text(script, encoding="utf-8")
    output.chmod(0o755)
    print(output, output.stat().st_size)
