"""Assemble the two current papers with a common guide and live cross-references."""

import re
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path

import pymupdf as pdf
import typst

from build_papers import PAPERS, RELEASE_EPOCH, ROOT

NAME = "Evaluation-actions-and-statistics.pdf"
GUIDE = ROOT / "reading-guide.pdf"
BLOB = "https://github.com/parsifal-wang-1995/hermite-trace-rank/blob/main/"
URL = "https://reader.invalid/"
FILES = {"G": "reader", "F": "foundation/evaluation", "S": "applications/statistics/indices"}
TITLES = {
    "G": "Reader’s guide",
    "F": "Evaluation actions on finite fibers",
    "S": "Critical points of linear covariance models",
}
COUNTS = {key: (10 if key == "G" else PAPERS[stem]) for key, stem in FILES.items()}
# Nonbreaking page numbers in each paper refer to the other manuscript.
CITATION = re.compile(r"[Pp]ages?~\d+(?:–\d+)?(?:(?:, | and )\d+(?:–\d+)?)*")


def destination(part, number):
    if not 1 <= number <= COUNTS[part]:
        raise ValueError(f"Reference outside {part}: {number}")
    return OFFSETS[part] + number - 1


OFFSETS = {"G": 0, "F": COUNTS["G"], "S": COUNTS["G"] + COUNTS["F"]}


def render(part):
    path = ROOT / (FILES[part] + ".typ")
    source = path.read_text(encoding="utf-8")
    if part != "G":
        other = "S" if part == "F" else "F"

        def citation(match):
            def refer(item):
                start, *end = map(int, re.findall(r"\d+", item[0]))
                destination(other, start)
                if end:
                    destination(other, end[0])
                    if end[0] < start:
                        raise ValueError(match[0])
                return f'#link("{URL}{other}/{start}")[{item[0]}]'

            return re.sub(r"(?:[Pp]ages?~)?\d+(?:–\d+)?", refer, match[0])

        source = CITATION.sub(citation, source)
        header = re.search(r"header: \[.*?\[([^\[\]]+) #h\(1fr\) RESEARCH DRAFT", source)[1]
        source = source.replace(header, f'#link("{URL}G/1")[{header}]', 1)
    data, warnings = typst.compile_with_warnings(
        source.encode(), root=str(ROOT), timestamp=RELEASE_EPOCH
    )
    if warnings:
        raise ValueError(warnings)
    doc = pdf.open(stream=data, filetype="pdf")
    if len(doc) != COUNTS[part]:
        raise ValueError(f"Layout changed in {part}")
    if part != "G":
        # Check that the reader has exactly the text of the distributed drafts.
        with pdf.open(path.with_suffix(".pdf")) as original:
            if doc.get_toc() != original.get_toc():
                raise ValueError(f"Bookmarks changed in {part}")
            for i, (page, old) in enumerate(zip(doc, original, strict=True), 1):
                if page.get_text().split() != old.get_text().split():
                    raise ValueError(f"Content changed on {part}{i}")
    return doc


@cache
def source_pages(part):
    """URLs covering the exact hand-paginated sections of the two source files."""
    name = FILES[part] + ".typ"
    lines = (ROOT / name).read_text(encoding="utf-8").splitlines()
    breaks = (
        [0] + [i for i, line in enumerate(lines, 1) if line == "#pagebreak()"] + [len(lines) + 1]
    )
    if len(breaks) != COUNTS[part] + 1:
        raise ValueError(f"Expected one source section per page in {name}")
    urls = []
    for before, after in zip(breaks, breaks[1:]):
        nonblank = [i for i in range(before + 1, after) if lines[i - 1].strip()]
        if not nonblank:
            raise ValueError(f"Empty section in {name} following line {before}")
        urls.append(f"{BLOB}{name}#L{nonblank[0]}-L{nonblank[-1]}")
    return urls


def target(part, link, guide_only):
    if link["kind"] in (pdf.LINK_GOTO, pdf.LINK_NAMED):
        return destination(part, link["page"] + 1)
    if link["kind"] == pdf.LINK_LAUNCH and link["file"] in (
        "../invariants/rank-inequalities.pdf",
        "../invariants/branch-filtrations.pdf",
        "../invariants/repetition-bounds.pdf",
        "../invariants/central-level.pdf",
    ):
        path = link["file"].removeprefix("../")
        if not (ROOT / path).is_file():
            raise ValueError(f"Missing archived article {path}")
        return BLOB + path
    if link["kind"] == pdf.LINK_URI:
        uri = link["uri"]
        if uri.startswith(URL):
            prefix, n = uri.removeprefix(URL).split("/")
            page = destination(prefix, int(n))
            if guide_only and prefix != "G":
                return source_pages(prefix)[int(n) - 1]
            return page
        if uri.startswith(("https://", "http://")):
            return uri
    raise ValueError(f"Unrecognized link in {part}: {link}")


def assemble(guide_only=False):
    bookmarks, labels, links = [], [], []
    with pdf.open() as book:
        for part in ("G",) if guide_only else FILES:
            offset = len(book)
            assert offset == OFFSETS[part]
            labels.append({"startpage": offset, "prefix": part, "firstpagenum": 1, "style": "D"})
            bookmarks.append([1, part + "   /   " + TITLES[part], offset + 1])
            with render(part) as src:
                if part == "G" and [p for _, _, p in src.get_toc()] != list(
                    range(2, COUNTS[part] + 1)
                ):
                    raise ValueError("Give each guide page after the cover one heading")
                bookmarks.extend(
                    [level + 1, title, offset + p] for level, title, p in src.get_toc()
                )
                book.insert_pdf(src, links=False)
                for page in src:
                    links.append(
                        [
                            (link["from"], target(part, link, guide_only))
                            for link in page.get_links()
                        ]
                    )
        # Resolve all links after the last page exists. Named destinations in
        # the two independent PDFs can otherwise shadow each other.
        for page, shortcuts in zip(book, links, strict=True):
            for box, dest in shortcuts:
                link = {"from": box}
                if isinstance(dest, int):
                    link.update(kind=pdf.LINK_GOTO, page=dest, to=pdf.Point(0, 0))
                else:
                    link.update(kind=pdf.LINK_URI, uri=dest)
                page.insert_link(link)
        book.set_toc(bookmarks, collapse=2)
        book.set_page_labels(labels)
        book.set_metadata(
            {
                "title": "Evaluation actions and statistical models",
                "subject": "Arithmetic tensor geometry and nonlinear algebra",
            }
        )
        data = book.tobytes(garbage=3, deflate=True, no_new_id=True)
    with pdf.open(stream=data, filetype="pdf") as check:
        if check.get_toc() != bookmarks or check.get_page_labels() != labels:
            raise ValueError("PDF outline or page labels changed")
        count = 0
        for page, expected in zip(check, links, strict=True):
            actual = Counter()
            for item in page.get_links():
                key = item["kind"]
                if key not in (pdf.LINK_GOTO, pdf.LINK_URI):
                    raise ValueError(item)
                actual[item["page"] if key == pdf.LINK_GOTO else item["uri"]] += 1
            if actual != Counter(dest for _, dest in expected) or 0 not in actual:
                raise ValueError(f"Link mismatch on {page.get_label()}")
            if any(b[0] < 40 or b[2] > 557 for b in page.get_text("blocks")):
                raise ValueError(f"Overflow on {page.get_label()}")
            count += actual.total()
        if guide_only:
            # Landing page links to every following guide page. All other
            # pages return to the first page in both output formats.
            local = {dest for _, dest in links[0] if isinstance(dest, int)}
            if local != set(range(COUNTS["G"])):
                raise ValueError(f"Guide navigation incomplete: {local}")
        print(f"Checked {len(check)} pages, {len(bookmarks)} bookmarks and {count} links.")
    return data


def publish(path, data, check_only):
    if check_only:
        if not path.exists() or path.read_bytes() != data:
            raise ValueError(f"Rebuild differs from {path}")
        print(f"Verified {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        print(f"Built {path}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "invariants/.build/reading" / NAME)
    parser.add_argument("--check", action="store_true", help="compare bytes without writing")
    parser.add_argument(
        "--guide-out",
        type=Path,
        default=GUIDE,
        help="the opening pages with links to the manuscript sources",
    )
    args = parser.parse_args()
    if args.out.resolve() == args.guide_out.resolve():
        parser.error("--out and --guide-out must be distinct")
    book = assemble()
    guide = assemble(guide_only=True)
    with (
        pdf.open(stream=book, filetype="pdf") as whole,
        pdf.open(stream=guide, filetype="pdf") as part,
    ):
        for i in range(len(part)):
            if whole[i].get_text() != part[i].get_text():
                raise ValueError(f"Guide differs from reader on page {i + 1}")
    publish(args.guide_out, guide, args.check)
    publish(args.out, book, args.check)
