"""Build the main paper and the statistics chapter with Typst and check pagination."""
from pathlib import Path

import pymupdf
import typst

ROOT = Path(__file__).resolve().parent
PAPERS = {"foundation/evaluation": 26, "applications/statistics/indices": 16}


def build(stem, pages):
    src = ROOT / (stem + ".typ")
    data, warnings = typst.compile_with_warnings(str(src))
    if warnings:
        raise ValueError(warnings)
    with pymupdf.open(stream=data, filetype="pdf") as doc:
        if len(doc) != pages or len(doc.get_toc()) < pages:
            raise ValueError(f"Check pagination and bookmarks in {stem}")
        for i, page in enumerate(doc, start=1):
            if len(page.get_text()) < 1100 or not any(
                level == 1 and number == i for level, _, number in doc.get_toc()
            ):
                raise ValueError(f"Check layout in {stem}, page {i}")
    src.with_suffix(".pdf").write_bytes(data)
    print(f"Built {stem}.pdf ({pages} pages)")


if __name__ == "__main__":
    for name, count in PAPERS.items():
        build(name, count)
