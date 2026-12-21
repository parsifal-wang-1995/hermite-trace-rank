"""Run the exact examples and compare them with the recorded results."""

from __future__ import annotations

import argparse
import difflib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CASES = (
    ("Can tensor rank recover the exponents?", "check_recovery.py"),
    ("Beyond degree", "check_invariants.py"),
    ("Evaluation tensors at three sites", "check_evaluation.py"),
    ("Symmetries of real root counts and One normal or two?", "check_geometry.py"),
)


def run_cases():
    chunks = []
    for title, filename in CASES:
        print(f"Checking {filename}", file=sys.stderr, flush=True)
        case = subprocess.run(
            [sys.executable, "-B", filename],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            check=True,
            text=True,
        )
        chunks.append(f"{title}\n{'=' * len(title)}\n{case.stdout.rstrip()}\n")
    return "\n".join(chunks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--print", action="store_true", help="Print the run instead of comparing"
    )
    options = parser.parse_args()
    result = run_cases()
    if options.print:
        print(result, end="")
        return
    baseline = (ROOT / "study-verification.txt").read_text(encoding="utf-8")
    if result != baseline:
        diff = difflib.unified_diff(
            baseline.splitlines(True),
            result.splitlines(True),
            fromfile="study-verification.txt",
            tofile="current run",
        )
        sys.stderr.writelines(diff)
        raise SystemExit("The computed examples differ from the record.")
    print("All four suites passed and match study-verification.txt.")


if __name__ == "__main__":
    main()
