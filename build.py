# /// script
# requires-python = ">=3.11"
# dependencies = ["typst==0.15.2", "PyMuPDF==2.3"]
# ///
"""Build both PDFs, check the shared article, or export the article separately."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
from urllib.parse import urlsplit

import pymupdf
import typst

ROOT = Path(__file__).resolve().parent
EPOCH = 1797897600  # Fixed timestamp for reproducible PDFs.
COMPANION = "Proofs, extensions and applications"
RESULT = r"(?:Theorem|Proposition|Corollary|Lemma|Definition) (?:\d+\.\d+[A-Z]?|[A-Z])"


@dataclass
class Edition:
    data: bytes
    pages: list[str]
    toc: list
    results: dict[str, int]

    def page_of(self, label: str) -> int:
        if label in self.results:
            return self.results[label]
        pages = [n for _, title, n in self.toc if title == label]
        if len(pages) != 1:
            raise ValueError(f"Missing or ambiguous destination: {label}")
        return pages[0]


def render(name: str, source: str) -> Edition:
    data, warnings = typst.compile_with_warnings(
        source.encode("utf-8"), root=str(ROOT), timestamp=EPOCH, ignore_system_fonts=True,
        sys_inputs={"edition": "foundation"} if name == "foundation" else {},
    )
    if warnings:
        raise ValueError("\n".join(w.diagnostic for w in warnings))

    with pymupdf.open(stream=data, filetype="pdf") as pdf:
        toc = pdf.get_toc()
        if not toc or not all(1 <= n <= len(pdf) for _, _, n in toc):
            raise ValueError(f"{name}: invalid bookmarks")
        pages, results = [], {}
        links = 0
        for n, page in enumerate(pdf, 1):
            where = f"{name}, page {n}"
            body = " ".join(page.get_text().split())
            if len(body) < 300 or "\ufffd" in body:
                raise ValueError(f"{where}: check typesetting")
            pages.append(body)
            for label in re.findall(rf"\b({RESULT}) \(", body):
                if label in results:
                    raise ValueError(f"{where}: duplicate statement of {label}")
                results[label] = n
            for x0, _, x1, *_ in page.get_text("blocks"):
                if x0 < 40 or x1 > page.rect.width - 40:
                    raise ValueError(f"{where}: check margins")
            for link in page.get_links():
                links += 1
                if link["kind"] == pymupdf.LINK_URI:
                    url = urlsplit(link["uri"])
                    if url.scheme != "https" or not url.netloc:
                        raise ValueError(f"{where}: malformed URL")
                elif not 0 <= link.get("page", -1) < len(pdf):
                    raise ValueError(f"{where}: broken link")
    print(f"{name}: {len(pages)} pages, {len(toc)} bookmarks, {links} links")
    return Edition(data, pages, toc, results)


def check_results(source: str, paper: Edition) -> None:
    kinds = {"theorem": "Theorem", "lemma": "Lemma", "prop": "Proposition", "cor": "Corollary"}
    labels = [
        f"{kinds[kind]} {number}"
        for kind, number in re.findall(r'^#(theorem|lemma|prop|cor)\("([^"]+)"', source, re.M)
    ]
    labels += [f"{k} {n}" for k, n in re.findall(r'^#st\("([^"]+)",\s*"([^"]+)"', source, re.M)]
    if len(set(labels)) != len(labels) or set(labels) != paper.results.keys():
        raise ValueError(f"Check numbered statements: {set(labels) ^ paper.results.keys()}")
    print(f"Found all {len(labels)} numbered statements in the paper.")


def check_bibliographies(source: str, paper: Edition, short: Edition) -> None:
    keys = re.findall(r'^#bib\("([^"]+)"', source, re.M)
    cited = set(re.findall(r'#citekey\("([^"]+)"', source))
    if len(keys) != len(set(keys)) or set(keys) != cited:
        raise ValueError(f"Check duplicate, missing or unused references: {set(keys) ^ cited}")

    markers = re.compile(r"\[(" + "|".join(map(re.escape, keys)) + r")\]")
    for name, doc in (("paper", paper), ("foundation", short)):
        start = doc.page_of("References") - 1
        used = set(markers.findall(" ".join(doc.pages[:start])))
        entries = markers.findall(" ".join(doc.pages[start:]))
        if entries != [key for key in keys if key in used] or (name == "paper" and used != cited):
            raise ValueError(f"{name}: bibliography and citations disagree")
        print(f"{name}: {len(entries)} distinct references, all cited")


def check_article(paper: Edition, short: Edition) -> None:
    # In the short edition the bibliography follows the article immediately.
    end = short.page_of("References") - 1
    if paper.page_of(COMPANION) != end + 1:
        raise ValueError("The editions disagree on the length of the article")
    if [t for t in paper.toc if t[2] <= end] != [t for t in short.toc if t[2] <= end]:
        raise ValueError("The article bookmarks differ")
    # Cross-references to the companion are printed as plain text in the short PDF.
    # Compare the text and coordinates of every word, ignoring link color and targets.
    with pymupdf.open(stream=paper.data, filetype="pdf") as a, \
            pymupdf.open(stream=short.data, filetype="pdf") as b:
        for i in range(end):
            left, right = a[i].get_text("words"), b[i].get_text("words")
            # A color change may split a PDF text run and round positions slightly.
            if len(left) != len(right) or any(
                x[4] != y[4] or any(abs(x[j] - y[j]) > 0.001 for j in range(4))
                for x, y in zip(left, right)
            ):
                raise ValueError(f"The editions differ on article page {i + 1}")
    print(f"Matching text and word positions on all {end} article pages.")


def notes_source(source: str, paper: Edition) -> str:
    # Keep the notes independently compilable with Typst.
    prefix, tail = source.split("#let targets = (\n")
    _, rest = tail.split("\n)\n", 1)
    labels = sorted(set(re.findall(rf"\b{RESULT}\b", rest)), key=lambda k: (paper.page_of(k), k))
    lines = [f'  "{label}": {paper.page_of(label)},' for label in labels]
    return prefix + "#let targets = (\n" + "\n".join(lines) + "\n)\n" + rest


def reading_guide(source: str, editions: dict[str, Edition]) -> str:
    def destination(m: re.Match) -> str:
        label, stem = m.groups()
        page = editions[stem].page_of(label)
        return f"[{label}]({stem}.pdf#page={page})"

    for stem, doc in editions.items():
        source = re.sub(
            rf"· \d+ pages\]\({stem}\.pdf\)", f"· {len(doc.pages)} pages]({stem}.pdf)", source
        )
    return re.sub(r"\[([^\]]+)\]\((paper|notes)\.pdf#page=\d+\)", destination, source)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--foundation", metavar="PDF", type=Path, help="export only the article")
    args = parser.parse_args()
    source = (ROOT / "paper.typ").read_text(encoding="utf-8")
    if args.foundation:
        path = args.foundation.resolve()
        if path.suffix.lower() != ".pdf" or path in (ROOT / "paper.pdf", ROOT / "notes.pdf"):
            parser.error("Choose a separate PDF for the foundation edition")
        outputs = {path: render("foundation", source).data}
    else:
        paper = render("paper", source)
        check_results(source, paper)
        short = render("foundation", source)
        check_article(paper, short)
        check_bibliographies(source, paper, short)
        notes_path, guide_path = ROOT / "notes.typ", ROOT / "README.md"
        text = notes_source(notes_path.read_text(encoding="utf-8"), paper)
        notes = render("notes", text)
        guide = reading_guide(
            guide_path.read_text(encoding="utf-8"), {"paper": paper, "notes": notes}
        )
        outputs = {
            ROOT / "paper.pdf": paper.data, ROOT / "notes.pdf": notes.data,
            notes_path: text.encode("utf-8"), guide_path: guide.encode("utf-8"),
        }

    changed = [p for p, data in outputs.items() if not p.is_file() or p.read_bytes() != data]
    if args.check and changed:
        raise SystemExit("Rebuild required for " + ", ".join(str(p) for p in changed))
    for path in changed:
        path.write_bytes(outputs[path])
        print(f"Wrote {path}")
    if not changed:
        print("All requested files match the sources.")


if __name__ == "__main__":
    main()
