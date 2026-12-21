"""Rebuild the six self-contained Lean Sturm certificates from the integer data."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT = HERE / "data" / "five-points.json"
TARGET = HERE.parent / "lean" / "DegreeInvariants" / "FiveCounts.lean"


def generate():
    source = [
        """module

public import DegreeInvariants.SturmCompute

/-!
# Real roots of the six eliminants for the five-point example

This file is generated deterministically by lab/sturm_data.py.
Theorem statements specify actual sets of real roots. The input lists
are the six primitive polynomials in lab/data/five-points.json.
The derivation of each eliminant by Singular is checked separately.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Five
open Mathlib.Tactic.RealRootCount Sturm

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
"""
    ]
    for config, rows in json.loads(INPUT.read_text()).items():
        for j, p in enumerate(rows):
            n = [[6, 1, 6], [5, 1, 5]][config == "triple"][j]
            key = f"{config}{j}"
            source.append(f"""
def {key} : List ℤ := {p}

theorem {key}_count : (interpret {key}).roots.toFinset.card = {n} := by
  exact sound (d := certificate {key}) (by decide +kernel)
""")

    return "".join(source) + "\nend DegreeInvariants.Five\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    opts = parser.parse_args()
    code = generate()
    if opts.emit:
        sys.stdout.write(code)
    else:
        assert TARGET.read_text() == code
        print("The Lean data for six Sturm certificates agree with the eliminants.")


if __name__ == "__main__":
    main()
