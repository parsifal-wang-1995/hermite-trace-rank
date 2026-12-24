# /// script
# requires-python = ">=3.11"
# dependencies = ["typst==0.15.2", "PyMuPDF==2.3"]
# ///
"""Build or verify the manuscripts, or export the foundation from the paper source."""

import argparse
import re
from pathlib import Path
from urllib.parse import urlsplit

import pymupdf
import typst

ROOT = Path(__file__).resolve().parent
EPOCH = 1797897600  # 2026-12-22 00:00 UTC


def render(stem: str) -> tuple[bytes, list[str]]:
    foundation = stem == "foundation"
    path = ROOT / ("paper.typ" if foundation else f"{stem}.typ")
    data, warnings = typst.compile_with_warnings(
        str(path), root=str(ROOT), timestamp=EPOCH, ignore_system_fonts=True,
        sys_inputs={"edition": "foundation"} if foundation else {},
    )
    if warnings:
        raise ValueError("\n".join(w.diagnostic for w in warnings))

    with pymupdf.open(stream=data, filetype="pdf") as doc:
        toc = doc.get_toc()
        if not toc or not all(1 <= dest <= len(doc) for _, _, dest in toc):
            raise ValueError(f"{stem}: invalid bookmarks")
        texts = []
        count = 0
        for page in doc:
            where = f"{stem}, page {page.number + 1}"
            body = " ".join(page.get_text().split())
            if len(body) < 300 or "\ufffd" in body:
                raise ValueError(f"{where}: check typesetting")
            texts.append(body)
            for block in page.get_text("blocks"):
                if block[0] < 40 or block[2] > page.rect.width - 40:
                    raise ValueError(f"{where}: check margins")
            for link in page.get_links():
                count += 1
                if link["kind"] == pymupdf.LINK_URI:
                    url = urlsplit(link["uri"])
                    if url.scheme != "https" or not url.netloc:
                        raise ValueError(f"{where}: malformed URL")
                elif not 0 <= link.get("page", -1) < len(doc):
                    raise ValueError(f"{where}: broken link")
        print(f"{stem}: {len(doc)} pages, {len(toc)} bookmarks, {count} links")
    return data, texts


def check_references(texts: dict[str, list[str]]) -> None:
    def check_target(stem: str, number: str, label: str) -> None:
        pages = texts[stem]
        if not 1 <= int(number) <= len(pages):
            raise ValueError(f"{stem}: invalid page {number} for {label}")
        if re.match(r"(Theorem|Proposition|Corollary|Lemma) ", label):
            if f"{label} (" not in pages[int(number) - 1]:
                raise ValueError(f"{label} is missing from {stem} page {number}")

    notes = (ROOT / "notes.typ").read_text(encoding="utf-8")
    for label, number in re.findall(r'^\s*"([^"]+)": (\d+),$', notes, re.MULTILINE):
        check_target("paper", number, label)

    guide = (ROOT / "README.md").read_text(encoding="utf-8")
    counts = re.findall(r"· (\d+) pages\]\((paper|notes)\.pdf\)", guide)
    if {stem: int(n) for n, stem in counts} != {k: len(v) for k, v in texts.items()}:
        raise ValueError("Check the page counts in README.md")
    for label, stem, number in re.findall(
        r"\[([^\]]+)\]\((paper|notes)\.pdf#page=(\d+)\)", guide
    ):
        check_target(stem, number, label)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument(
        "--foundation", metavar="PDF", type=Path,
        help="export just the main theorem, proof and references to this path",
    )
    args = parser.parse_args()
    if args.foundation:
        output = args.foundation.resolve()
        if output.suffix.lower() != ".pdf" or output in (ROOT / "paper.pdf", ROOT / "notes.pdf"):
            parser.error("Choose a separate PDF for the foundation edition")
        data, _ = render("foundation")
        if args.check:
            if not output.is_file() or output.read_bytes() != data:
                raise SystemExit(f"Foundation edition differs from {output}")
            print("Foundation PDF matches the source.")
        else:
            output.write_bytes(data)
            print(f"Wrote {output}")
        return

    paper, pages = render("paper")
    notes, examples = render("notes")
    check_references({"paper": pages, "notes": examples})
    if args.check:
        _, short = render("foundation")
        guide = (ROOT / "README.md").read_text(encoding="utf-8")
        if f"{len(short)}-page foundation edition" not in guide:
            raise ValueError("Check the foundation page count in README.md")
        entries = re.findall(
            r"\| (\d+)–(\d+) \| \[([^]]+)\]\(paper\.pdf#page=\d+\) \|", guide
        )
        if not entries:
            raise ValueError("Missing foundation reading guide")
        for first, last, label in entries:
            if not 1 <= int(first) <= int(last) <= len(short):
                raise ValueError(f"Check the foundation range for {label}")
            if f"{label} (" not in short[int(first) - 1]:
                raise ValueError(f"Check the foundation page for {label}")
        title = "1.1 The noncrossing criterion"
        if any(title not in part[0] for part in (short, pages)) or (
            short[0].split(title)[-1] != pages[0].split(title)[-1]
        ):
            raise ValueError("The two editions disagree on the main theorem")

        def statement(part: list[str], label: str, end: str) -> str:
            # Normalize line wrapping and discretionary hyphens in the PDF text.
            start = label + " ("
            found = [page.split(start, 1)[1] for page in part if start in page]
            if len(found) == 1:
                def normalize(text: str) -> str:
                    return re.sub(r"[\s\xad]+", "", text)

                body, marker, _ = normalize(found[0]).partition(normalize(end))
                if marker and body:
                    return body
            raise ValueError(f"Check {label} and its page break")

        for label, end in (
            ("Theorem 3.6", "all other dimensions one."),
            ("Theorem 3.8A", "positive multiples of 32."),
            ("Theorem 3.8C", "occurs exactly when 𝑎 = 𝑏."),
            ("Theorem 3.8D", "positive multiples of sixteen."),
            ("Theorem 6.11", "trivially valued ℚ."),
            ("Theorem 6.11A", "complete family of common values."),
            ("Corollary 6.11B", "recover the whole height."),
            ("Proposition 6.11C", "supremum is attained."),
            ("Theorem 6.12", "no finite attainment."),
            ("Corollary 6.13", "exp(𝑟∗/𝑤𝑖))−1 = 1."),
            ("Theorem 6.14", "> 𝑔𝑠(𝑋7)."),
            ("Theorem 6.15", "is uniform."),
            ("Theorem 6.16", "of sum one."),
            ("Proposition 6.16A", "over the laws."),
            ("Theorem 6.16B", "Proof."),
            ("Theorem 6.17", "all pairing orders are zero."),
            ("Proposition 6.18", "of distinct residues."),
            ("Theorem 6.19", "both sides of Theorem 3.6."),
            ("Theorem 6.20", "recover the full height."),
            ("Theorem 6.21", "height of an unknown tensor."),
            ("Theorem 6.22", "includes the internal optimization."),
        ):
            if statement(short, label, end) != statement(pages, label, end):
                raise ValueError(f"The statements of {label} differ")
    for stem, data in (("paper", paper), ("notes", notes)):
        path = ROOT / f"{stem}.pdf"
        if args.check:
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f"Rebuild {path.name} with python build.py")
        else:
            path.write_bytes(data)
    print("Both PDFs match the sources." if args.check else "Wrote paper.pdf and notes.pdf.")


if __name__ == "__main__":
    main()
