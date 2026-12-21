"""Generate and check the eight Lean certificates from the marked score equations.

The construction uses the maximal minors of a five by four matrix, the
adjugate of a small univariate matrix and integer exact divisions. Neither
the stored x_1 eliminants nor a Groebner basis are inputs. The default mode
compares the eight generated Lean files byte for byte. Use --write to update.
"""

from __future__ import annotations

import argparse
from itertools import combinations
from math import gcd
from pathlib import Path

from five_points import CONFIGS, EXPECTED, HIGH, LOW, verify_eliminant
from sympy import Matrix, Poly, diag, symbols
from sympy.polys.matrices import DomainMatrix

DIRECTORY = Path(__file__).resolve().parents[1] / "lean" / "DegreeInvariants"
PRIME = 101
SEPARATED = [200 ** (4 - i) for i in range(5)]
Z, R = symbols("z r")


def coefficient_list(p):
    return list(map(int, reversed(p.all_coeffs()))) if p else []


def determinant(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def integer_kernel(points):
    forms = Matrix([(1, x, y) for x, y in points])
    c = Matrix.hstack(*forms.T.nullspace())
    assert c.shape == (5, 2) and all(x.is_Integer for x in c)
    return c


def projection_matrix(points, j, line, high=None):
    """The equations are negative determinants in the order used by Lean."""
    d = j + 1
    c = integer_kernel(points)
    h = Matrix([1 + Z * x + R * y for x, y in points])
    a = Matrix.hstack(
        Matrix(high or HIGH[j]), diag(*(t**d for t in h)) * c, diag(*LOW[j]) * h
    )
    minors = [
        Poly(-a.extract(ids, range(4)).det(method="berkowitz"), Z, R)
        for ids in list(combinations(range(5), 4))[:4]
    ]
    blocks = (2, 3) if line else (0, 1, 2)
    single = 0 if line else 3
    labels = [(i, k) for i in blocks for k in range(d)] + [(single, 0)]
    n = len(labels)
    rows = []
    for i, k in labels:
        assert minors[i].degree(R) + k < n
        values = [0] * n
        for (u, v), a in minors[i].terms():
            values[v + k] += a * Z**u
        rows.append(values)
    return Matrix(rows), labels


def projection(points, j, line, high=None):
    matrix, labels = projection_matrix(points, j, line, high)
    m = DomainMatrix.from_Matrix(matrix)
    adj, det = m.adj_det()
    raw = Poly(m.domain.to_sympy(det), Z)
    weight, p = raw.primitive()
    if p.LC() < 0:
        weight, p = -weight, -p
    a = adj.to_Matrix()
    u = [Poly(x, Z) for x in a.row(0)]
    v = [Poly(x, Z) for x in a.row(1)]
    den, num = u[0], v[0]
    # Jacobi's complementary minor identity gives exact divisions.
    w = [(den * y - num * x).exquo(raw) for x, y in zip(u, v)]
    scale = gcd(*(int(q.content()) for q in [den, num, *w]))
    den, num, *w = [q.exquo_ground(scale) for q in [den, num, *w]]
    scale = gcd(int(weight), *(int(q.content()) for q in u))
    u = [q.exquo_ground(scale) for q in u]
    weight = int(weight) // scale
    for multipliers, target in [
        (u, [weight * p]),
        (w, [-num, den]),
    ]:
        expected = [t.as_expr() for t in target] + [0] * (len(labels) - len(target))
        actual = Matrix([[t.as_expr() for t in multipliers]]) * matrix
        assert all(Poly(a - b, Z).is_zero for a, b in zip(actual, expected))

    def group(values):
        blocks = [[] for _ in range(4)]
        for (i, k), value in zip(labels, values):
            assert k == len(blocks[i])
            blocks[i].append(coefficient_list(value))
        return "⟨" + ",\n    ".join(map(str, blocks)) + "⟩"

    return p, den, num, f"⟨{group(u)},\n   {group(w)},\n   {weight}⟩", len(labels)


def inverse_data(points, j, p, den, num, high=None):
    c = integer_kernel(points)
    rows = []
    for i, (x, y) in enumerate(points):
        f = den * (1 + Z * x) + num * y
        t = f ** (j + 1)
        rows.append(((high or HIGH[j])[i], c[i, 0] * t, c[i, 1] * t, f * LOW[j][i]))

    def minor(k):
        return determinant(
            *[[rows[i][3 if a == k else a] for a in range(3)] for i in (0, 3, 4)]
        )

    e, t, u, v = map(minor, (-1, 0, 1, 2))
    quotients = []
    for i in (1, 2):
        a, b, c, h = rows[i]
        quotients.append((t * a + u * b + v * c - e * h).exquo(p))
    return e, t, *quotients


def exclusion(p, q, prime=PRIME):
    p, q = (a.set_modulus(prime) for a in (p, q))
    u, v, g = p.gcdex(q)
    assert g.is_one and (u * p + v * q).is_one
    return f"⟨{coefficient_list(u)}, {coefficient_list(v)}⟩"


def generate(name, j, separated=False):
    points = CONFIGS[name]
    line = name == "triple"
    stem = name.title() + ("Real" if separated else str(j)) + "Projection"
    high = SEPARATED if separated else None
    p, den, num, forward, size = projection(points, j, line, high)
    e, t, q1, q2 = inverse_data(points, j, p, den, num, high)
    n, real, rank = counts = verify_eliminant(coefficient_list(p))
    baseline = EXPECTED[name][j]
    expected = (baseline[0],) * 3 if separated else baseline
    assert counts == expected and int(p.LC()) % PRIME
    assert size == (3 - int(line)) * (j + 1) + 1
    ex = [exclusion(p, q) for q in (den, e, t, p.diff())]
    print(name, j, "matrix", size, "complex", n, "real", real, "rank", rank, flush=True)
    flag = str(line).lower()
    case = f"separated {flag}" if separated else f"experiment {flag} {j}"
    parent = "SeparatedSample" if separated else "MarkedInputs"
    valid = "separated_valid _ _" if separated else "marked_valid _ _ _"
    title = "at sample ratio 200" if separated else f"with score exponent {j}"
    text = f"""module

public import DegreeInvariants.{parent}

/-!
# The {name} configuration {title}

Generated by lab/critical_certificates.py. All identities, nonzero
tests and Sturm signs are checked by Lean. The projection uses a
{size} by {size} polynomial matrix, whose construction is outside the trust base.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant.{stem}
open Mathlib.Tactic.RealRootCount

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def plan : Plan :=
  ⟨{coefficient_list(p)},
   {coefficient_list(den)},
   {coefficient_list(num)}⟩

def forward : Forward :=
  {forward}

def backward : Backward :=
  ⟨{ex[0]},
   {ex[1]},
   {ex[2]},
   {coefficient_list(q1)},
   {coefficient_list(q2)}⟩

def simple : Exclusion := {ex[3]}

theorem forward_ok : forward.test ({case}) plan := by decide +kernel
theorem backward_ok : backward.test {PRIME} ({case}) plan := by decide +kernel
theorem simple_ok : simple.test {PRIME} plan.p (coeffDerivative plan.p) := by decide +kernel

theorem certified : Certified ({case}) plan {PRIME} :=
  ⟨⟨forward,forward_ok⟩,⟨backward,backward_ok⟩,⟨simple,simple_ok⟩⟩

theorem counts :
    Nat.card (({case}).Solutions ℂ) = {n} ∧
    Nat.card (({case}).Solutions ℝ) = {real} := by
  let : Fact (Nat.Prime {PRIME}) := ⟨by decide⟩
  exact ⟨certified.complex ({valid}),
    certified.real ({valid}) (by decide +kernel)⟩

end DegreeInvariants.Eliminant.{stem}
"""
    return DIRECTORY / f"{stem}.lean", text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name in CONFIGS:
        for j, separated in [(0, False), (1, False), (2, False), (1, True)]:
            path, text = generate(name, j, separated)
            if args.write:
                path.write_text(text, encoding="utf-8")
            else:
                assert path.read_text(encoding="utf-8") == text, path
    print("Eight projection and inverse certificates agree with the marked systems.")


if __name__ == "__main__":
    main()
