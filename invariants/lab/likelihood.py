"""Exact arithmetic for the seven-outcome example in real-degrees.tex.

Run python3 lab/likelihood.py --json for the rational univariate representations.
No numerical approximations enter the root and sign certificates.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from itertools import combinations, pairwise
from math import comb, factorial, prod

from genus import collinear, coordinates, genus_two_naive, pencils
from sympy import Poly, Rational, degree, subresultants, symbols

X, Y = symbols("X Y")


def sign_on(p: Poly, lo, hi) -> str:
    """Certify a constant sign on a rational interval by Horner's rule."""
    a = b = 0
    for c in p.all_coeffs():
        vals = (a * lo, a * hi, b * lo, b * hi)
        a, b = min(vals) + c, max(vals) + c
    assert b < 0 or 0 < a
    return "-" if b < 0 else "+"


def solve(data: list[int]) -> dict:
    """Certify all solutions as R(X)=0, Y=Q(X), with exact signs."""
    n, lines = pencils(3, 0)
    points = coordinates(n, lines)[:7]
    assert points == [(0, 0), (1, 4), (2, 8), (4, 20), (5, 25), (3, 18), (4, 24)]
    ax = sum(x for x, y in points)
    by = sum(y for x, y in points)
    normals = [(7 * x - ax, 7 * y - by) for x, y in points]
    assert all(x * y for x, y in normals)
    f = [1 + x * X + y * Y for x, y in normals]
    assert sum(f) == 7
    # The probability forms are f_i/7. Constants cancel in d log f_i.
    grad = [
        sum(u * normals[i][j] * prod(f[:i] + f[i + 1 :]) for i, u in enumerate(data))
        for j in range(2)
    ]
    for g in grad:
        assert Poly(g, X, Y).total_degree() == degree(g, Y) == 6
    seq = subresultants(*grad, Y)
    linear, res = seq[-2:]
    assert degree(linear, Y) == 1 and degree(res, Y) == 0
    r = Poly(res, X, domain="QQ").monic()
    assert r.degree() == 36

    # All crossings project to different X-coordinates in this chart.
    crossings = {
        (Rational(b - d, a * d - b * c), Rational(c - a, a * d - b * c))
        for (a, b), (c, d) in combinations(normals, 2)
    }
    assert len(crossings) == len({x for x, y in crossings}) == 15
    costs = Counter()
    for x, y in crossings:
        m = sum(1 + a * x + b * y == 0 for a, b in normals)
        costs[m] += 1
        r = r.exquo(Poly((X - x) ** ((m - 1) ** 2), X, domain="QQ"))
        assert r.eval(x) != 0
        # Rule out other solutions above a crossing independently
        # of the local length argument in the paper.
        p, q = (Poly(g.subs(X, x), Y, domain="QQ") for g in grad)
        assert p.gcd(q).sqf_part().monic() == Poly(Y - y, Y, domain="QQ")
    assert costs == {2: 12, 3: 3}
    assert r.degree() == 12 and r.is_sqf

    # The subresultant is A(X)Y+B(X). Check the original gradients and
    # every denominator in the quotient ring QQ[X]/(r).
    a = Poly(linear.coeff(Y, 1), X, domain="QQ")
    b = Poly(linear.subs(Y, 0), X, domain="QQ")
    q = (-b * a.invert(r)).rem(r)
    assert (a * q + b).rem(r).is_zero
    values = [Poly(1 + x * X, X, domain="QQ") + q.mul_ground(y) for x, y in normals]
    assert all(v.gcd(r).is_one for v in values)
    for j in range(2):
        v = r.zero
        for i, u in enumerate(data):
            term = r.one.mul_ground(u * normals[i][j])
            for k, value in enumerate(values):
                if k != i:
                    term = (term * value).rem(r)
            v += term
        assert v.rem(r).is_zero

    # Disjoint sign changes (or exact roots) certify all twelve roots.
    roots = []
    for (lo, hi), multiplicity in r.intervals(eps=Rational(1, 10**35)):
        assert multiplicity == 1
        assert (lo == hi and r.eval(lo) == 0) or r.eval(lo) * r.eval(hi) < 0
        if roots:
            assert Rational(roots[-1]["X"][1]) < lo
        signs = "".join(sign_on(v, lo, hi) for v in values)
        roots.append({"X": [str(lo), str(hi)], "signs": signs})
    chambers = [root["signs"] for root in roots]
    assert len(roots) == len(set(chambers)) == 12
    assert chambers.count("+" * 7) == 1
    return {
        "data": data,
        "seven_times_probabilities": [str(v) for v in f],
        "R_descending": [
            str(c) for c in r.clear_denoms()[1].primitive()[1].all_coeffs()
        ],
        "Y_equals_Q_descending": [str(c) for c in q.all_coeffs()],
        "roots": roots,
    }


def distribution(n: int, groups: list[int]) -> Counter:
    """Coefficient of Z^s T^j counts subsets of size s with j complete triples."""
    extra = n - sum(2 * d + 1 for d in groups)
    assert extra >= 0
    hist = Counter({(k, 0): comb(extra, k) for k in range(extra + 1)})
    for d in groups:
        block = Counter({(k, 0): comb(2 * d, k) for k in range(2 * d + 1)})
        for j in range(d + 1):
            for k in range(d - j + 1):
                block[1 + 2 * j + k, j] += comb(d, j) * comb(d - j, k) * 2**k
        nxt = Counter()
        for (k, i), a in hist.items():
            for (l, j), b in block.items():
                nxt[k + l, i + j] += a * b
        hist = nxt
    assert hist.total() == 2**n
    return hist


def all_sizes(n: int, t: int, a: Counter, b: Counter) -> None:
    """Verify the Eulerian expression via independent histogram counts."""
    eulerian = [1]
    for j in range(1, t - 1):
        nxt = [0] * (j + 1)
        for l, c in enumerate(eulerian):
            nxt[l] += c * (l + 1)
            nxt[l + 1] += c * (j - l)
        eulerian = nxt
    assert n >= 3 * t and sum(eulerian) == factorial(t - 1)
    coeffs = [0] * (n + 1)
    for j in range(n - 3 * t + 1):
        for l, c in enumerate(eulerian):
            coeffs[2 * t + 1 + j + l] += (
                factorial(t) * comb(n - 3 * t, j) * (-1) ** l * c
            )
    delta = Counter()
    for s, l in a.keys() | b.keys():
        delta[s] += (a[s, l] - b[s, l]) * l**t
    assert [delta[s] for s in range(n + 1)] == coeffs
    nonzero = [x for x in coeffs if x]
    assert sum(x * y < 0 for x, y in pairwise(nonzero)) == t - 2
    if (n, t) == (56, 3):
        assert all(delta[s] > 0 for s in range(7, 31))
        assert delta[31] == 0 and all(delta[s] < 0 for s in range(32, 56))


def cutoff_check() -> None:
    for t in range(2, 7):
        groups = [
            [t - i for i in range(parity, t, 2) for _ in range(comb(t, i))]
            for parity in (0, 1)
        ]
        n = max(sum(2 * d + 1 for d in group) for group in groups)
        for j in range(1, t + 1):
            x, y = [sum(factorial(j) * comb(d, j) for d in group) for group in groups]
            assert x - y == (factorial(t) if j == t else 0)
        a, b = (distribution(n, group) for group in groups)
        all_sizes(n, t, a, b)
        for s in range(2 * t + 1):
            assert all(a[s, j] == b[s, j] for j in range(s + 1))
        for j in range(t + 1):
            s = 2 * t + 1
            assert a[s, j] - b[s, j] == (-1) ** (t - j) * comb(t, j)
        for order in range(t + 1):
            diff = sum(
                (a[s, j] - b[s, j]) * (comb(s - 1, 2) - j) ** order
                for j in range(t + 1)
            )
            assert diff == ((-1) ** t * factorial(t) if order == t else 0)
        if t == 3:
            assert n == 16
            for group in groups:
                start = 0
                lines = set()
                for d in group:
                    for i in range(d):
                        lines.add(
                            frozenset((start, start + 1 + 2 * i, start + 2 + 2 * i))
                        )
                    start += 2 * d + 1
                coordinates(n, lines)
                raw = Counter(
                    (s, sum(t <= set(subset) for t in lines))
                    for s in range(n + 1)
                    for subset in combinations(range(n), s)
                )
                assert raw == distribution(n, group)
    halves = [distribution(56, group) for group in ([3, 1, 1, 1], [2, 2, 2])]
    all_sizes(56, 3, *halves)
    assert [[h[7, j] for j in range(3, -1, -1)] for h in halves] == [
        [1, 4422, 1748103, 230164874],
        [0, 4425, 1748100, 230164875],
    ]


def seven_cell_comparison() -> None:
    """Compute every ordered pair, then the degree of each retained set."""
    star = [(0, 0), (1, 4), (2, 8), (4, 20), (5, 25), (3, 18), (4, 24)]
    triangle = [(0, 0), (2, 0), (0, 2), (1, 0), (0, 1), (1, 1), (2, 3)]
    a, b = map(collinear, (star, triangle))
    assert a == set(map(frozenset, [(0, 1, 2), (0, 3, 4), (0, 5, 6)]))
    assert b == set(map(frozenset, [(0, 1, 3), (0, 2, 4), (1, 2, 5)]))
    assert genus_two_naive(7, a) == genus_two_naive(7, b)
    for s in range(4, 8):
        histograms = []
        for points in (star, triangle):
            counts = Counter()
            lines = collinear(points)
            for subset in combinations(range(7), s):
                tau = sum(line <= set(subset) for line in lines)
                ranks = []
                for k in range(s + 1):
                    for test in combinations(subset, k):
                        ranks.append((k, 2 if frozenset(test) in lines else min(k, 3)))
                for d in (1, 2, 3):
                    value = sum(
                        (-1) ** (3 + k) * d**r * (d - 1) ** (3 - r) for k, r in ranks
                    )
                    uniform = sum(
                        comb(s, k)
                        * (-1) ** (3 + k)
                        * d ** min(k, 3)
                        * (d - 1) ** max(3 - k, 0)
                        for k in range(s + 1)
                    )
                    assert value == uniform - d * d * tau
                    if d == 1:
                        assert value == comb(s - 1, 2) - tau
                        counts[value] += 1
            histograms.append(counts)
        if s == 6:
            assert histograms == [{8: 6, 10: 1}, {7: 1, 8: 3, 9: 3}]
        else:
            assert histograms[0] == histograms[1]


def main() -> None:
    seven_cell_comparison()
    cutoff_check()
    results = [solve(data) for data in ([1] * 7, list(range(1, 8)))]
    assert sorted(r["signs"] for r in results[0]["roots"]) == sorted(
        r["signs"] for r in results[1]["roots"]
    )
    if sys.argv[1:] == ["--json"]:
        print(json.dumps(results, indent=2))
    else:
        print(
            "Seven-cell pair, all 16384 genus-two observations and three degree types OK"
        )
        print(
            "All Eulerian coefficients and sign changes for t = 2..6, all subsets on 16 points, 56-point example OK"
        )
        for result in results:
            print("u =", result["data"], "degree 36 - 12 - 3*4 = 12")
            print("12 real, 1 positive:", *(r["signs"] for r in result["roots"]))


if __name__ == "__main__":
    main()
