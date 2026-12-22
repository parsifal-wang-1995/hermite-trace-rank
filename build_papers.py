"""Build both Typst manuscripts and verify their pagination and navigation."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re

import pymupdf
import typst

ROOT = Path(__file__).resolve().parent
PAPERS = {"foundation/evaluation": 431, "applications/statistics/indices": 374}
GUIDES = {
    "foundation/evaluation": (372, 393, 396, 402, 404, 406, 410, 416, 426, 356, 369, 2, 7, 145, 287, 335, 431),
    "applications/statistics/indices": (2, 17, 368, 323, 96, 173, 47, 102, 233, 273, 280, 297, 329, 344, 352, 357, 374),
}
INDEXES = {
    "foundation/evaluation": (2, 10, 18, 27, 30, 35, 40, 44, 54, 59, 63, 68, 73, 80, 84, 87, 94, 99, 110, 124, 134, 145, 160, 174, 189, 206, 233, 243, 255, 271, 278, 287, 304, 308, 315, 323, 335, 346, 351, 356, 369, 372, 381, 391, 396, 406, 410, 416, 422, 426),
    "applications/statistics/indices": (2, 17, 28, 41, 47, 63, 90, 102, 110, 121, 126, 140, 146, 155, 173, 184, 192, 203, 211, 219, 230, 233, 250, 273, 280, 297, 323, 329, 344, 352, 357, 368),
}
PARTS = {
    "foundation/evaluation": (1, 2, 18, 30, 40, 54, 73, 87, 94, 99, 110, 124, 134, 145, 160, 174, 189, 206, 233, 243, 255, 271, 278, 287, 304, 315, 323, 335, 346, 356, 372, 396, 416, 431),
    "applications/statistics/indices": (1, 2, 17, 28, 41, 47, 63, 90, 102, 110, 126, 146, 155, 173, 184, 192, 203, 219, 233, 250, 273, 280, 297, 323, 329, 344, 352, 357, 368, 374),
}


# Both drafts carry this release date. Pin the metadata to make rebuilds
# byte-reproducible under the same compiler and fonts.
RELEASE_EPOCH = 1797897600  # 2026-12-22 UTC


def build(stem, pages, check_only=False):
    src = ROOT / (stem + ".typ")
    data, warnings = typst.compile_with_warnings(
        str(src), timestamp=int(os.environ.get("SOURCE_DATE_EPOCH", RELEASE_EPOCH))
    )
    if warnings:
        raise ValueError(warnings)
    with pymupdf.open(stream=data, filetype="pdf") as doc:
        toc = doc.get_toc()
        if len(doc) != pages or tuple(p for level, _, p in toc if level == 1) != PARTS[stem]:
            raise ValueError(f"Check pagination and bookmarks in {stem}")
        if [p for level, _, p in toc if level == 2] != list(range(1, pages+1)):
            raise ValueError(f"Every page must have a level-two bookmark in {stem}")
        guide = tuple(link["page"]+1 for link in doc[0].get_links()
                      if link.get("page", -1) > 0)
        if guide != GUIDES[stem]:
            raise ValueError(f"Check reading guide destinations in {stem}: {guide}")
        index = tuple(link["page"]+1 for link in doc[guide[-1]-1].get_links()
                      if link.get("page", -1) > 0)
        if index[:len(INDEXES[stem])] != INDEXES[stem]:
            raise ValueError(f"Check topic index destinations in {stem}: {index}")
        sections = src.read_text(encoding="utf-8").split("#pagebreak()")
        if len(sections) != pages:
            raise ValueError(f"Check manual page breaks in {stem}")
        for i, page in enumerate(doc, start=1):
            if len(page.get_text()) < 1100:
                raise ValueError(f"Check layout in {stem}, page {i}")
            targets = [link["page"]+1 for link in page.get_links() if "page" in link]
            if 1 not in targets or not all(1 <= p <= pages for p in targets):
                raise ValueError(f"Check internal links in {stem}, page {i}")
            if i > 1:
                references = re.findall(r"[Pp]ages? (\d+)(?:–(\d+))?", sections[i-1])
                for start, end in references:
                    if int(start) not in targets or end and not int(start) <= int(end) <= pages:
                        raise ValueError(f"Check reference to {start} in {stem}, page {i}")
            for box in page.get_text("blocks"):
                if box[0] < 40 or box[2] > 557:
                    raise ValueError(f"Check horizontal overflow in {stem}, page {page.number+1}")
    pdf = src.with_suffix(".pdf")
    if not pdf.exists() or data != pdf.read_bytes():
        if check_only:
            raise ValueError(f"Rebuild differs from {pdf}. Check the compiler and fonts.")
        pdf.write_bytes(data)
    action = "Verified" if check_only else "Built"
    print(f"{action} {stem}.pdf ({pages} pages)")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare bytes without writing")
    args = parser.parse_args()
    for name, count in PAPERS.items():
        build(name, count, check_only=args.check)
