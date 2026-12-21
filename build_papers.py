"""Build the main paper and the statistics chapter with Typst and check pagination."""
import os
from pathlib import Path

import pymupdf
import typst

ROOT = Path(__file__).resolve().parent
PAPERS = {"foundation/evaluation": 93, "applications/statistics/indices": 154}
GUIDES = {
    "foundation/evaluation": (2, 10, 18, 27, 30, 35, 40, 44, 54, 59, 63, 68, 73, 80, 84, 87),
    "applications/statistics/indices": (2, 17, 28, 41, 47, 63, 90, 102, 110, 121, 126, 140, 146),
}


# Both drafts carry this release date. Pin the metadata to make rebuilds
# byte-reproducible under the same compiler and fonts.
RELEASE_EPOCH = 1797811200  # 2026-12-21 UTC


def build(stem, pages):
    src = ROOT / (stem + ".typ")
    data, warnings = typst.compile_with_warnings(
        str(src), timestamp=int(os.environ.get("SOURCE_DATE_EPOCH", RELEASE_EPOCH))
    )
    if warnings:
        raise ValueError(warnings)
    with pymupdf.open(stream=data, filetype="pdf") as doc:
        if len(doc) != pages or len(doc.get_toc()) < pages:
            raise ValueError(f"Check pagination and bookmarks in {stem}")
        guide = tuple(link["page"]+1 for link in doc[0].get_links() if "page" in link)
        if guide != GUIDES[stem]:
            raise ValueError(f"Check reading guide destinations in {stem}: {guide}")
        for i, page in enumerate(doc, start=1):
            if len(page.get_text()) < 1100 or not any(
                level == 1 and number == i for level, _, number in doc.get_toc()
            ):
                raise ValueError(f"Check layout in {stem}, page {i}")
        for page in doc:
            for box in page.get_text("blocks"):
                if box[0] < 40 or box[2] > 557:
                    raise ValueError(f"Check horizontal overflow in {stem}, page {page.number+1}")
    pdf = src.with_suffix(".pdf")
    if not pdf.exists() or data != pdf.read_bytes():
        pdf.write_bytes(data)
    print(f"Built {stem}.pdf ({pages} pages)")


if __name__ == "__main__":
    for name, count in PAPERS.items():
        build(name, count)
