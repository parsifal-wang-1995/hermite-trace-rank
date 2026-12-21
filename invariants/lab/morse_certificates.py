"""Exact sign certificates for the thirty separated covariance points.

Two matrices independently compute a polynomial in the same projection.
A sign change isolates a point on the real line. Integer enclosures with
outward rounding certify the coordinates and all three leading principal
minors of its Hessian. Run with --write to update the two Lean tables.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import pairwise

from critical_certificates import (
    CONFIGS,
    DIRECTORY,
    LOW,
    SEPARATED,
    coefficient_list,
    projection,
)
from morse_flags import Model
from morse_flags import rows as lifted
from score_pencil import polynomial, project, recover, residual
from sympy import Rational

PRECISION = 512
SCALE = 1 << PRECISION
DEPTH = 224


@dataclass(frozen=True)
class Box:
    lo: int
    hi: int

    @staticmethod
    def const(x):
        return Box(x * SCALE, x * SCALE)

    def __add__(self, other):
        if isinstance(other, int):
            other = Box.const(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            other = Box.const(other)
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        products = (a * c, a * d, b * c, b * d)
        return Box(min(products) // SCALE, -((-max(products)) // SCALE))

    __rmul__ = __mul__

    def inv(self):
        assert self.sign
        return Box(SCALE**2 // self.hi, -((-(SCALE**2)) // self.lo))

    @property
    def sign(self):
        assert self.lo <= self.hi
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        raise ArithmeticError("unresolved sign")

    def evaluate(self, coeffs):
        b = Box.const(0)
        for c in reversed(coeffs):
            b = self * b + c
        return b


def signs(points, sample, z, q, f):
    r = z.evaluate(f) * z.evaluate(q).inv()
    a = [(1 + z * x + r * y).inv() for x, y in points]
    t = 5 * sum(h * v for h, v in zip(sample, a)).inv()
    x = [t * v for v in a]
    weights = [(2 * h * v - 1) * v * v for h, v in zip(sample, x)]
    rows = [(1, i, j) for i, j in points]

    def entry(i, j):
        return sum(w * b[i] * b[j] for w, b in zip(weights, rows))

    a, b, c, d, e, f = [entry(i, j) for i in range(3) for j in range(i, 3)]
    det2 = a * d - b * b
    det3 = a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)
    pivots = [1, a.sign, det2.sign, det3.sign]
    index = sum(left != right for left, right in pairwise(pivots))
    return tuple(v.sign for v in x), tuple(pivots[1:]), index


def enumerate_points(name, sample=SEPARATED):
    pts = CONFIGS[name]
    p, q, f, _, _ = projection(pts, 1, name == "triple", sample)
    forms = [(1, x, y) for x, y in pts]
    a, _ = project(forms, sample, LOW[1], 2, 1)
    u = residual(forms, a, 2, 1)
    assert polynomial(u).monic() == p.to_field().monic()
    recover(forms, sample, LOW[1], 2, 1, a, u)
    return enclosures(pts, sample, p, q, f)


def enclosures(pts, sample, p, q, f):
    polys = [coefficient_list(t) for t in [p, q, f]]
    balls = []
    for (l, h), k in p.intervals(eps=Rational(1, 2**DEPTH)):
        assert k == 1
        # Round outwards and keep the interval strictly open.
        skip = 1 << (PRECISION - DEPTH)
        low = (int(l.p * 2**DEPTH // l.q) - 1) * skip
        high = (int(h.p * 2**DEPTH // h.q) + 2) * skip
        assert not balls or balls[-1][1] < low
        assert (
            Box(low, low).evaluate(polys[0]).sign
            * Box(high, high).evaluate(polys[0]).sign
            == -1
        )
        pattern, minors, index = signs(pts, sample, Box(low, high), *polys[1:])
        balls.append((low, high, pattern, minors, index))
    return balls


def report(name, sample=SEPARATED):
    balls = enumerate_points(name, sample)
    counts = tuple(sum(w[-1] == i for w in balls) for i in range(3))
    good = tuple(sum(w[-1] == i and min(w[2]) > 0 for w in balls) for i in range(3))
    print(f"{name} ratio {sample[-2]}, real {len(balls)}, indices {counts}, PD {good}")
    print(
        "    "
        + " ".join(
            "".join("+" if s > 0 else "-" for s in b[2]) + f"[{b[-1]}]" for b in balls
        )
    )
    return balls, counts, good


def generate(name):
    balls, counts, good = report(name)
    tally = Counter(
        (sum((1 << i) for i, t in enumerate(pat) if t < 0), k)
        for _, _, pat, _, k in balls
    )
    assert tally == Model(lifted(CONFIGS[name])).signs()
    line = name == "triple"
    assert counts == ((5, 6, 2) if line else (6, 8, 3))
    assert good == ((2, 1, 0) if line else (3, 2, 0))
    n = len(balls)
    flag = str(line).lower()
    parent = name.title() + "RealProjection"
    stem = name.title() + "Indices"
    rows = []
    for a, b, pattern, _, i in balls:
        marks = ",".join(str(t > 0).lower() for t in pattern)
        rows.append(f"⟨⟨{a},\n      {b}⟩,\n     ![{marks}],{i}⟩")
    table = ",\n    ".join(rows)
    check = " ∧\n    ".join(
        f"(separated {flag}).morseCount {str(pos).lower()} {i} = {v}"
        for pos, group in [(False, counts), (True, good)]
        for i, v in enumerate(group)
    )
    text = f"""module

public import DegreeInvariants.IndexCertificates
public import DegreeInvariants.{parent}

/-!
# The {n} real covariance points of the {name} configuration

Generated by lab/morse_certificates.py. The endpoints have denominator
2^512. Each row gives an interval, the coordinate signs and the negative
index. The kernel checks the table against the original equations.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant.{stem}
open {parent}

set_option maxRecDepth 50000
set_option maxHeartbeats 32000000

def rows : Fin {n} → IndexRow :=
  ![{table}]

theorem ok : IndexRow.checkAll (separated {flag}) plan rows := by decide +kernel

theorem certified_table :
    (∃ f : Fin {n} ≃ (separated {flag}).Solutions ℝ,
      ∀ i, (rows i).Describes (separated {flag}) (f i).val) ∧
    (separated {flag}).morseCount = IndexRow.tally rows := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact certified.audit (separated_valid ℝ {flag}) ⟨rfl,by intro i; fin_cases i <;> rfl⟩
    counts.2 ok

theorem indices :
    {check} := by
  rw [certified_table.2]
  decide +kernel

end DegreeInvariants.Eliminant.{stem}
"""
    return DIRECTORY / f"{stem}.lean", text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name in CONFIGS:
        p, text = generate(name)
        if args.write:
            p.write_text(text, encoding="utf-8")
        else:
            assert p.read_text(encoding="utf-8") == text, p
    print("Both Hessian tables checked against both projection matrices.")


if __name__ == "__main__":
    main()
