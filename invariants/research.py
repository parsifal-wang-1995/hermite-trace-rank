"""Build and validate the study collection. Run from invariants/ with Python 3.11."""

from __future__ import annotations

import argparse
import hashlib
import os
import posixpath
import re
import shutil
import subprocess
import sys
import zipfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import pymupdf as pdf

from lean.standalone import PACKAGES, collect

HERE = Path(__file__).resolve().parent
GUIDE = "research-guide"
MAIN = [GUIDE, "hierarchy", "central-level", "branch-filtrations", "repetition-bounds"]
PRIMARY = [
    "Guide",
    "Restriction hierarchy",
    "Principal partition",
    "Curve rings",
    "Copy budgets",
]
TABS = [
    "Guide",
    "Recovery",
    "Sparse roots",
    "Degrees",
    "Statistics",
    "Rank inequalities",
]
PAPER = re.compile(r"^\| \[([^\]]+)\]\(([a-z-]+)\.pdf\) \| (\d+) \| (.+) \|$")
GROUP = re.compile(r"^### (\d+)\. (.+)$")
MDLINK = re.compile(r"\]\(([^)]+)\)")
INK = (0.094, 0.176, 0.26)
TEAL = (0, 0.395, 0.365)
MUTE = (0.275, 0.365, 0.44)
PALE = (0.91, 0.965, 0.95)
BROWN = (0.60, 0.27, 0.09)
DATE = (2026, 12, 18, 12, 0, 0)
BUILD = HERE / ".build" / "manuscripts"


@dataclass(frozen=True)
class Paper:
    title: str
    stem: str
    pages: int
    description: str

    @property
    def source(self):
        return HERE / (self.stem + ".tex")

    @property
    def pdf(self):
        return HERE / (self.stem + ".pdf")


def catalog():
    groups = []
    for line in (HERE / "RESEARCH.md").read_text().splitlines():
        if m := GROUP.match(line):
            assert int(m[1]) == len(groups) + 1
            groups.append((m[2], []))
        if m := PAPER.match(line):
            groups[-1][1].append(Paper(m[1], m[2], int(m[3]), m[4]))
    papers = [Paper("What three sites recover", GUIDE, 12, "")]
    papers += [p for _, section in groups for p in section]
    assert len(groups) == 5 and len({p.stem for p in papers}) == len(papers) == 39
    assert sum(p.pages for p in papers) == 600
    return papers, groups


def hashes(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(papers):
    BUILD.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797566400", FORCE_SOURCE_DATE="1")
    for paper in papers:
        log = BUILD / (paper.stem + ".txt")
        with log.open("w") as destination:
            result = subprocess.run(
                [
                    "latexmk",
                    "-pdf",
                    "-silent",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-outdir=" + str(BUILD),
                    paper.source.name,
                ],
                cwd=HERE,
                env=env,
                stdout=destination,
                stderr=subprocess.STDOUT,
                check=False,
            )
        latex = (BUILD / (paper.stem + ".log")).read_text(errors="replace")
        bad = [
            s
            for s in latex.splitlines()
            if re.search(r"Overfull|Underfull|Warning:|^!", s)
        ]
        if result.returncode or bad:
            raise SystemExit(
                f"TeX issue in {paper.stem} ({log})\n" + "\n".join(bad[:12])
            )
        candidate = BUILD / paper.pdf.name
        with pdf.open(candidate) as doc:
            assert len(doc) == len(doc.get_toc()) == paper.pages, paper.stem
        changed = not paper.pdf.exists() or hashes(candidate) != hashes(paper.pdf)
        if changed:
            shutil.copyfile(candidate, paper.pdf)
        print("Rebuilt" if changed else "Verified", paper.stem, flush=True)


def verify_sources(papers):
    for file in (
        "../README.md",
        "../foundation/README.md",
        "../applications/README.md",
        "../RESEARCH-LOG.md",
        "../BACKGROUND.md",
        "../foundation/lean/README.md",
        "README.md",
        "RESEARCH.md",
        "AUDIT.md",
        "lean/README.md",
        "lab/README.md",
        "checks/README.md",
    ):
        path = HERE / file
        for link in MDLINK.findall(path.read_text()):
            if "://" in link or link.startswith("#"):
                continue
            name, _, frag = link.partition("#")
            local = path.parent / name
            assert local.exists(), (file, link)
            if frag.startswith("page="):
                with pdf.open(local) as doc:
                    assert 1 <= int(frag[5:]) <= len(doc), (file, link)
    urls = set()
    for p in papers:
        source = p.source.read_text()
        assert source.count("\\page{") == p.pages and source.endswith(
            "\\end{document}\n"
        ), p.stem
        with pdf.open(p.pdf) as doc:
            assert doc.metadata["title"] and len(doc) == p.pages, p.stem
            assert [i[2] for i in doc.get_toc()] == list(range(1, len(doc) + 1)), p.stem
            for pg in doc:
                assert len(pg.get_text().strip()) > 370, (p.stem, pg.number)
                for b in pg.get_text("blocks"):
                    assert (
                        b[0] > 0
                        and b[1] > 0
                        and b[2] < pg.rect.width + 1
                        and b[3] < pg.rect.height + 1
                    ), (p.stem, pg.number, b[:4])
                for link in pg.get_links():
                    if "uri" in link:
                        assert link["uri"].startswith(("https://", "http://")), (
                            p.stem,
                            link["uri"],
                        )
                        urls.add(link["uri"])
    print(
        f"Checked Markdown links, {len(papers)} TeX/PDF pairs, {sum(p.pages for p in papers)} pages and {len(urls)} distinct external URL targets (syntax only)."
    )


def verify_proof_index():
    log = (HERE / "checks/lean.txt").read_text()
    thms = re.findall(
        r"^#print axioms (\S+)$", (HERE / "lean/Check.lean").read_text(), re.MULTILINE
    )
    assert len(set(thms)) == len(thms) == 560
    assert f"Verified axiom lists for {len(thms)} declarations." in log
    for thm in thms:
        assert (
            f"'{thm}' depends on axioms:" in log
            or f"'{thm}' does not depend on any axioms" in log
        ), thm
    modules = {
        "DegreeInvariants." + p.stem
        for p in (HERE / "lean/DegreeInvariants").glob("*.lean")
    }
    modules.add("DegreeInvariants")
    assert Counter(re.findall("^replaying (\\S+)$", log, re.MULTILINE)) == Counter(
        {m: 2 for m in modules}
    )
    assert re.search(r"Checked [0-9]+ declarations with no errors$", log.rstrip())
    standalone = (HERE / "checks/standalone.txt").read_text()
    assert set(re.findall(r"^== (\w+)\.lean ==$", standalone, re.MULTILINE)) == set(
        PACKAGES
    )
    for name, (_, declarations) in PACKAGES.items():
        code = collect(name)
        assert "import DegreeInvariants." not in code
        section = standalone.split(f"== {name}.lean ==\n", 1)[1].split("\n== ", 1)[0]
        reported = re.findall(r"^'DegreeInvariants\.([^']+)' ", section, re.MULTILINE)
        assert reported == declarations, name
    for file, count in [("core", 21), ("standard", 51), ("commands", 53)]:
        record = (HERE / ("checks/" + file + ".txt")).read_text()
        assert record.count("PASS ") == count and f"Passed {count} of {count}" in record
    assert (
        "4 saturated lengths and Jacobian checks at characteristic 0 OK"
        in (HERE / "checks/rational.txt").read_text()
    )
    for path in (HERE / "lab/data").iterdir():
        assert hashes(path) in (HERE / "checks/README.md").read_text()
    print(
        f"Recorded checks match {len(thms)} results, {len(modules)} modules and {len(PACKAGES)} standalone choices."
    )


def txt(page, x, y, text, size=11, font="helv", color=INK, limit=480):
    width = pdf.get_text_length(text, fontname=font, fontsize=size)
    assert width <= limit, (text, width, limit)
    page.insert_text((x, y), text, fontname=font, fontsize=size, color=color)


def wrap(text, size, width):
    lines = []
    for word in text.split():
        if (
            lines
            and pdf.get_text_length(
                lines[-1] + " " + word, fontname="helv", fontsize=size
            )
            <= width
        ):
            lines[-1] += " " + word
        else:
            lines.append(word)
    return lines


def link(page, rect, index):
    page.insert_link(
        {"kind": pdf.LINK_GOTO, "from": rect, "page": index, "to": pdf.Point(0, 0)}
    )


def section_index(page, k, title, papers, starts):
    txt(
        page,
        44,
        68,
        f"RESEARCH COLLECTION     /     {k:02d}   OF   05",
        10,
        "hebo",
        TEAL,
    )
    txt(page, 44, 102, title, 24, "hebo")
    txt(
        page,
        44,
        127,
        "Select a paper to open it. Use the tabs at the top to return to a section.",
        10,
        "helv",
        MUTE,
    )
    top = 150
    height = min(79, 640 // len(papers))
    for i, paper in enumerate(papers):
        y = top + i * height
        page.draw_line((44, y), (550, y), color=(0.72, 0.82, 0.82), width=0.75)
        txt(page, 45, y + 21, f"{i + 1:02d}", 10, "hebo", BROWN)
        txt(page, 71, y + 21, paper.title, 13, "hebo", TEAL, 425)
        txt(page, 513, y + 21, f"{paper.pages} pp", 9, "helv", MUTE, 38)
        lines = wrap(paper.description, 10.5, 463)
        assert len(lines) <= 3
        for n, line in enumerate(lines):
            txt(page, 71, y + 40 + 14 * n, line, 10.5, "helv", INK, 463)
        link(page, pdf.Rect(40, y + 2, 553, y + height - 1), starts[paper.stem])
    txt(
        page,
        44,
        814,
        "Each paper has its own page numbers. The PDF outline includes every section.",
        10,
        "helv",
        MUTE,
    )


def nav(page, items, current):
    left = 29
    width = (page.rect.width - 2 * left) / len(items)
    for k, (label, anchor) in enumerate(items):
        x = left + k * width
        box = pdf.Rect(x, 10, x + width - 2, 26)
        if k == current:
            page.draw_rect(box, color=None, fill=PALE, width=0)
        w = pdf.get_text_length(label, fontname="hebo", fontsize=8)
        txt(
            page,
            x + (width - w) / 2,
            21,
            label,
            8,
            "hebo",
            TEAL if k == current else MUTE,
            width - 3,
        )
        link(page, box, anchor)


def make_volume(papers, groups, filename, focus):
    doc = pdf.open()
    outline = []
    labels = []
    starts = {}
    indices = []
    owner = []
    links = 0
    byname = {p.stem: p for p in papers}

    def insert(paper, k, level):
        nonlocal links
        start = starts[paper.stem] = len(doc)
        outline.append([level, paper.title, start + 1])
        labels.append(
            {
                "startpage": start,
                "prefix": f"{len(starts):02d}-",
                "style": "D",
                "firstpagenum": 1,
            }
        )
        with pdf.open(paper.pdf) as src:
            toc = src.get_toc()
            links += sum(1 for pg in src for item in pg.get_links() if "uri" in item)
            doc.insert_pdf(src)
            outline.extend([level + 1, item[1], start + item[2]] for item in toc[1:])
            owner.extend([k] * len(src))

    insert(byname[GUIDE], 0, 1)
    if focus:
        for k, stem in enumerate(MAIN[1:], 1):
            insert(byname[stem], k, 1)
        items = list(zip(PRIMARY, [starts[s] for s in MAIN], strict=True))
        title = "Three-site recovery"
    else:
        for k, (name, section) in enumerate(groups, 1):
            indices.append(len(doc))
            labels.append(
                {
                    "startpage": len(doc),
                    "prefix": f"Index {k}",
                    "style": "",
                    "firstpagenum": 1,
                }
            )
            outline.append([1, name, len(doc) + 1])
            doc.new_page(width=595.276, height=841.89)
            owner.append(k)
            for paper in section:
                insert(paper, k, 2)
        for k, (idx, (name, section)) in enumerate(
            zip(indices, groups, strict=True), 1
        ):
            section_index(doc[idx], k, name, section, starts)
        items = list(zip(TABS, [0, *indices], strict=True))
        title = "What three sites recover | Collected studies"

    for page in doc:
        nav(page, items, owner[page.number])
    doc.set_metadata(
        {
            "title": title,
            "subject": "Study guide and research manuscripts in nonlinear algebra",
        }
    )
    doc.set_toc(outline, collapse=1)
    doc.set_page_labels(labels)
    doc.save(filename, garbage=4, deflate=True, no_new_id=True)
    doc.close()
    with pdf.open(filename) as check:
        assert len(check) == len(owner) and len(check.get_toc()) == len(outline)
        copied = 0
        for pg in check:
            goto = set()
            for item in pg.get_links():
                if "uri" in item:
                    copied += 1
                elif item["kind"] == pdf.LINK_GOTO:
                    assert 0 <= item["page"] < len(check)
                    goto.add(item["page"])
            assert {i[1] for i in items} <= goto, (filename, pg.number)
            if pg.number in indices:
                k = indices.index(pg.number)
                assert {starts[p.stem] for p in groups[k][1]} <= goto
        assert copied == links, (filename, copied, links)
        print(
            f"Verified {filename.name}, {len(check)} pages, {len(outline)} bookmarks and {links} source links."
        )


def write_zip(path, root, entries):
    with zipfile.ZipFile(
        path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6
    ) as archive:
        for name, data in sorted(entries.items()):
            assert not str(name).startswith("/") and ".." not in Path(name).parts, name
            item = zipfile.ZipInfo(root + "/" + name, DATE)
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            content = (
                data.read_bytes() if isinstance(data, Path) else data.encode("utf-8")
            )
            archive.writestr(item, content)
    with zipfile.ZipFile(path) as archive:
        assert archive.testzip() is None
        assert len(archive.infolist()) == len(entries)
        paths = set(archive.namelist())
        for name in paths:
            if not name.endswith(".md"):
                continue
            for url in MDLINK.findall(archive.read(name).decode("utf-8")):
                if "://" in url or url.startswith("#"):
                    continue
                target = posixpath.normpath(
                    posixpath.join(posixpath.dirname(name), url.partition("#")[0])
                )
                assert target in paths or any(p.startswith(target+"/") for p in paths), (
                    path, name, target
                )
        print(f"Verified {path.name}, {len(entries)} files.")


def bundle(papers, groups, out):
    out.mkdir(exist_ok=True, parents=True)
    reader = out / "Evaluation-actions-and-statistics.pdf"
    guide = out / "reading-guide.pdf"
    subprocess.run(
        [sys.executable, "-B", str(HERE.parent / "build_reader.py"),
         "--out", str(reader), "--guide-out", str(guide)],
        check=True,
    )
    if guide.read_bytes() != (HERE.parent / guide.name).read_bytes():
        raise ValueError("Rebuild the standalone guide before packaging")
    focused = out / "Three-site-recovery.pdf"
    complete = out / "Collected-studies.pdf"
    make_volume(papers, groups, focused, True)
    make_volume(papers, groups, complete, False)
    generated = {}
    for name in PACKAGES:
        dest = out / (name + ".lean")
        dest.write_text(collect(name), encoding="utf-8")
        generated["standalone/" + dest.name] = dest
    project = {}
    for mask in [
        "lean/*.lean",
        "lean/DegreeInvariants/*.lean",
        "lean/lean-toolchain",
        "lean/*.toml",
        "lean/*.json",
        "lean/README.md",
        "lean/standalone.py",
        "lean/verify_standalone.py",
        "lean/verify.sh",
        "lean/.gitignore",
        "checks/lean.txt",
        "checks/standalone.txt",
        "checks/ade-centers.txt",
        "checks/covariance-jets.txt",
        "hierarchy.pdf",
        "central-level.pdf",
        "repetition-bounds.pdf",
        "recovering-supports.pdf",
    ]:
        for path in HERE.glob(mask):
            project[path.relative_to(HERE).as_posix()] = path
    current = {
        rel: HERE.parent / rel
        for rel in ("foundation/evaluation.pdf", "applications/statistics/indices.pdf")
    }
    readme = """# Three-site recovery

[Foundation](foundation/evaluation.pdf) · [Statistics chapter](applications/statistics/indices.pdf)

[Guide and central papers](Three-site-recovery.pdf) · [Proof map](lean/README.md) · [Kernel checks](checks/lean.txt) · [Standalone checks](checks/standalone.txt)

For the hierarchy, read [ThreeSiteHierarchy.lean](standalone/ThreeSiteHierarchy.lean). For the principal partition formula, see [CentralLevel.lean](standalone/CentralLevel.lean). For whole-branch recovery, use [BranchFiltrations.lean](standalone/BranchFiltrations.lean) and [RepetitionBounds.lean](standalone/RepetitionBounds.lean). For the real-root example, use [FivePointRoots.lean](standalone/FivePointRoots.lean).

The Lake project in `lean/` uses Lean and Mathlib v4.37.0. To check the entire library from this directory run

```sh
cd lean
lake exe cache get
bash verify.sh
```

The external checker run is `bash verify.sh --full`. The 33 files in `standalone/` are alternative single-file presentations. With the project's dependencies installed, check one at a time. For example, from `lean/` run `lake env lean -DautoImplicit=false ../standalone/ThreeSiteHierarchy.lean`.

The proof map specifies the boundary of the formalization. The midpoint price formula and hierarchy follow from explicit tensor laws in Lean. Existence of the functional is an external input. The proof map lists the assumptions of the principal partition theorem, the geometric inputs and the applications with written proofs.
"""
    proof = out / "Three-site-Lean.zip"
    write_zip(
        proof,
        "three-site-lean",
        {
            **project,
            **current,
            "lean/README.md": (HERE / "lean/README.md").read_text().replace(
                "../../foundation/", "../foundation/"
            ).replace("../../applications/", "../applications/"),
            **generated,
            "README.md": readme,
            "Three-site-recovery.pdf": focused,
        },
    )
    others = {}
    for mask in [
        "checks/*.txt",
        "checks/README.md",
        "lab/*.py",
        "lab/grid.sing",
        "lab/README.md",
        "lab/requirements.txt",
        "lab/data/five-points.json",
        "lab/data/covariance_6_17.txt.gz",
        "lab/data/exceptional_heights.txt.gz",
        "research.py",
        "research-requirements.txt",
        "style.tex",
        "RESEARCH.md",
        "README.md",
        "AUDIT.md",
        ".gitignore",
        "three-sites.pdf",
        "three-sites.tex",
        "recovering-supports.pdf",
        "recovering-supports.tex",
        "start-here.pdf",
        "start-here.tex",
        "Makefile",
        "check_recovery.py",
        "check_audit.py",
        "check_common.py",
        "check_evaluation.py",
        "verify.py",
        "verification.txt",
        "requirements.txt",
    ]:
        for path in HERE.glob(mask):
            others[path.relative_to(HERE).as_posix()] = path
    for p in papers:
        for path in [p.pdf, p.source]:
            others[path.name] = path
    # Earlier proofs linked from the applications guide but outside the volume.
    for stem in ("morse-recovery", "real-spectrum", "variance-modes", "orthant-degree"):
        for ext in ("tex", "pdf"):
            path = HERE / f"{stem}.{ext}"
            others[path.name] = path
    # Include both active manuscripts with their own build and check commands.
    # Keep the stable archive paths so the reading guides work after extraction.
    sources = {}
    for mask in (
        "foundation/*.py", "foundation/*.typ", "foundation/README.md",
        "foundation/lean/*.lean", "foundation/lean/ATG/*.lean",
        "foundation/lean/verify.sh", "foundation/lean/README.md",
        "applications/statistics/*.typ", "applications/README.md",
        "paper-requirements.txt", "build_papers.py", "verify_papers.py",
        "reader.typ", "build_reader.py",
        "RESEARCH-LOG.md", "BACKGROUND.md", "check.py", "expected-output.txt",
        "hermite-trace-rank.tex", "hermite-trace-rank.pdf", "requirements.txt",
        "degrees-before-solving/*.md", "degrees-before-solving/*.py",
        "degrees-before-solving/*.tex", "degrees-before-solving/*.pdf",
        "degrees-before-solving/*.txt",
    ):
        for path in HERE.parent.glob(mask):
            sources[path.relative_to(HERE.parent).as_posix()] = path
    home = (HERE.parent / "README.md").read_text(encoding="utf-8")
    heading, body = home.split("\n", 1)
    home = heading + f"\n\n[Open the combined reader]({reader.name})\n" + body
    full = out / "Three-site-research.zip"
    write_zip(
        full,
        "three-site-research",
        {
            "README.md": home + "\n\n" + readme.replace(
                "# Three-site recovery", "## Archived volumes and standalone proofs"
            ).replace(
                "(lean/README.md)", "(invariants/lean/README.md)"
            )
            .replace("(checks/", "(invariants/checks/")
            .replace("`lean/`", "`invariants/lean/`")
            .replace("\ncd lean\n", "\ncd invariants/lean\n")
            .replace("../standalone/", "../../standalone/")
            + "\nThe [research collection](invariants/RESEARCH.md) includes the individual papers, TeX sources, computations, data and instructions. The [collected volume](Collected-studies.pdf) has a clickable index for each of five topics.\n",
            "Three-site-recovery.pdf": focused,
            reader.name: reader,
            guide.name: guide,
            "Collected-studies.pdf": complete,
            **generated,
            **current,
            **sources,
            **{
                "invariants/" + key: path for key, path in {**project, **others}.items()
            },
        },
    )
    targets = [reader, guide, focused, complete, proof, full, *generated.values()]
    (out / "Checksums.sha256").write_text(
        "".join(f"{hashes(path)}  {path.name}\n" for path in sorted(targets)),
        encoding="utf-8",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "build", "bundle"])
    parser.add_argument("--out", type=Path, default=HERE / ".build" / "reading")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable Python assertions when running these checks.")
    papers, groups = catalog()
    if args.action == "build":
        build(papers)
    verify_sources(papers)
    verify_proof_index()
    if args.action == "bundle":
        bundle(papers, groups, args.out.resolve())


if __name__ == "__main__":
    main()
