"""Optional reading edition. Run make reader with PyMuPDF installed."""

import argparse
import string
from pathlib import Path

import pymupdf as pdf

ROOT = Path(__file__).resolve().parent
ARTICLES = (
    ("recovering-supports", "Can tensor rank recover the exponents?", 26),
    ("beyond-degree", "Beyond degree", 20),
    ("three-sites", "Evaluation tensors at three sites", 18),
    ("real-symmetries", "Symmetries of real root counts", 14),
    ("one-normal", "One normal or two?", 7),
)


def assemble(cover, destination):
    with pdf.open(cover) as title, pdf.open() as book:
        if len(title) != 1:
            raise ValueError("Contents must fit on one page")
        book.insert_pdf(title)
        labels = [{"startpage": 0, "prefix": "Contents", "style": ""}]
        bookmarks = [[1, "Contents", 1]]
        targets = []
        for letter, (stem, name, count) in zip(string.ascii_uppercase, ARTICLES):
            with pdf.open(ROOT / (stem + ".pdf")) as part:
                first = len(book)
                if len(part) != count:
                    raise ValueError(f"Recheck page references for {name}")
                book.insert_pdf(part)
                labels.append(
                    {
                        "startpage": first,
                        "prefix": letter + "-",
                        "style": "D",
                        "firstpagenum": 1,
                    }
                )
                bookmarks.append([1, f"{letter}   {name}", first + 1])
                for _, caption, number in part.get_toc():
                    if number != 1:
                        bookmarks.append([2, caption, first + number])
                targets.append((name, first))

        index = book[0]
        for name, first in targets:
            hits = index.search_for(name)
            if len(hits) != 1:
                raise ValueError(f"Expected one contents entry for {name}")
            rect = hits[0]
            rect.x0, rect.x1 = 65, 525
            index.insert_link(
                {
                    "kind": pdf.LINK_GOTO,
                    "from": rect,
                    "page": first,
                    "to": pdf.Point(0, 0),
                }
            )

        for number in range(1, len(book)):
            page = book[number]
            width = page.rect.width
            back = pdf.Rect(width / 2 - 23, 21, width / 2 + 23, 40)
            if page.get_textbox(back).strip():
                raise ValueError(
                    f"Contents return link would cover text on page {number + 1}"
                )
            page.insert_text(
                (width / 2 - 17.5, 34),
                "Contents",
                fontsize=8.5,
                fontname="helv",
                color=(0, 0.38, 0.36),
            )
            page.insert_link(
                {"kind": pdf.LINK_GOTO, "from": back, "page": 0, "to": pdf.Point(0, 0)}
            )
        book.set_metadata(
            {
                "title": "What does a degree remember?",
                "subject": "Sparse systems, real roots and arithmetic tensor geometry",
                "keywords": "BKK, tensor rank, Hermite, real solutions, ramification",
            }
        )
        book.set_page_labels(labels)
        book.set_toc(bookmarks, collapse=1)
        book.save(destination, garbage=4, deflate=True)
    with pdf.open(destination) as result:
        if [
            link["page"]
            for link in result[0].get_links()
            if link["kind"] == pdf.LINK_GOTO
        ] != [p for _, p in targets]:
            raise ValueError("Contents link verification failed")
        if any(
            not any(link.get("page") == 0 for link in result[i].get_links())
            for i in range(1, len(result))
        ):
            raise ValueError("A return link is missing")
        print(
            f"{destination.name} has {len(result)} pages with verified contents and return links."
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cover", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    assemble(args.cover, args.destination)
