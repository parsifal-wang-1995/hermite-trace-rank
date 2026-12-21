"""Exact upper and lower bounds by weighted elimination over Q[t].

The iteration itself only reads entries of the input matrix. It never
constructs a minor table or a tensor power. The small tests compare it
with the independent enumeration in placed.py. All decisions and all
inequality checks use exact arithmetic. Decimal endpoints are rounded
outwards after the calculations.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction as F

from five_points import CONFIGS
from placed import Radical, bits, midpoint, minor_table, roots
from sympy import QQ, Poly, Symbol

T = Symbol("t")


def times(x: Radical, y: Radical) -> Radical:
    return Radical((a * b, v * w) for a, v in x.terms for b, w in y.terms)


def finite_order(p: Poly) -> int:
    if p.is_zero:
        raise ValueError("The zero polynomial has infinite order.")
    return p.monoms()[-1][0]


def maxima(matrix, cols, den, q):
    shift = finite_order(den)
    for j in cols:
        nonzero = [
            (finite_order(row[j]), i)
            for i, row in enumerate(matrix)
            if not row[j].is_zero
        ]
        if nonzero:
            order, i = min(nonzero)
            assert order >= shift
            yield j, i, q ** (order - shift)


def eliminate(matrix, cols, q, prices):
    """One unscaled triangular presentation, via fraction-free elimination.

    The current active rectangle represents the actual rows divided by
    den. The Bareiss update is exact under the selected row/column swaps.
    Label ties go to the first column, then the first row.
    """
    den = Poly(1, T, domain=QQ)
    remaining = list(cols)
    weights = [F(0)] * len(prices)
    while matrix and remaining:
        winner = None
        for j, i, w in maxima(matrix, remaining, den, q):
            if (
                winner is None
                or (prices[winner[0]].scale(w) - prices[j].scale(winner[2])).sign() > 0
            ):
                winner = (j, i, w)
        if winner is None:
            break
        j, i, weights[j] = winner
        remaining.remove(j)
        row, p = matrix[i], matrix[i][j]
        matrix = [
            {k: (p * r[k] - r[j] * row[k]).exquo(den) for k in remaining}
            for a, r in enumerate(matrix)
            if a != i
        ]
        den = p
    return weights


@dataclass(frozen=True)
class Interval:
    rounds: int
    lower: Radical
    upper_squared: Radical
    cap: Radical
    weighted: bool
    active: int

    def check(self, exact=None):
        assert (self.upper_squared - self.lower.square()).sign() >= 0
        if not self.weighted:
            s = times(self.lower, Radical.sqrt(self.rounds))
            assert (
                (s + self.cap.scale(F(1, 2))).square()
                - self.upper_squared.scale(self.rounds)
            ).sign() >= 0
        elif exact is not None:
            lim = self.lower + exact.scale(F(self.active, self.rounds))
            assert (lim.square() - self.upper_squared).sign() >= 0
        if exact is not None:
            assert (exact - self.lower).sign() >= 0
            assert (self.upper_squared - exact.square()).sign() >= 0

    def decimal(self, digits=6):
        """Rigorous interval in Z, using integer comparisons on both ends."""
        n = 10**digits

        def floor_root(w):
            lo, hi = 0, 1
            while (w - Radical.scalar(F(hi * hi, n * n))).sign() >= 0:
                lo, hi = hi, 2 * hi
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if (w - Radical.scalar(F(mid * mid, n * n))).sign() >= 0:
                    lo = mid
                else:
                    hi = mid
            return lo

        lo, hi = floor_root(self.lower.square()), floor_root(self.upper_squared)
        if self.upper_squared != Radical.scalar(F(hi * hi, n * n)):
            hi += 1

        def fmt(k):
            return f"{k // n}.{k % n:0{digits}d}"

        return f"[{fmt(lo)}, {fmt(hi)}]"


def iterate(
    rows: Sequence[Sequence], q: F = F(1, 2), *, weighted=True, check_steps=False
) -> Iterator[Interval]:
    """Generate the bracket after each round, keeping the best trial so far.

    The input rows are polynomials in T over QQ. Zero columns can be
    ignored, including an entire matrix of zeros. With weighted=True,
    the round weights are 1, 3, 5, ... . Set it to False for unit weights.
    """
    q = F(q)
    if not 0 < q < 1 or not rows or len({len(row) for row in rows}) != 1:
        raise ValueError("Use a rectangular input with rows and 0 < q < 1.")
    matrix = [[Poly(x, T, domain=QQ) for x in row] for row in rows]
    n = len(matrix[0])
    caps = [F(0)] * n
    for j, _, v in maxima(matrix, range(n), Poly(1, T, domain=QQ), q):
        caps[j] = v
    cols = [j for j in range(n) if caps[j]]
    cap = roots(caps)
    x = [F(0)] * n
    best = None
    m = 0
    while True:
        w = 2 * m + 1 if weighted else 1
        prices = [roots((a, a + w * u)) for a, u in zip(x, caps)]
        c = eliminate(matrix, cols, q, prices)
        assert all(0 <= v <= u for v, u in zip(c, caps))
        # Rationalize each reciprocal with the difference of the two roots.
        paid = sum((prices[j] for j in cols), Radical.scalar(0))
        score = sum(
            (
                (Radical.sqrt(x[j] + w * caps[j]) - Radical.sqrt(x[j])).scale(
                    c[j] / (w * caps[j])
                )
                for j in cols
                if c[j]
            ),
            Radical.scalar(0),
        )
        trial = times(paid, score)
        if best is None or (trial - best).sign() < 0:
            best = trial
        new = [a + w * v for a, v in zip(x, c)]
        if check_steps:
            s, t = roots(x), roots(new)
            assert (times(t - s, paid) - trial.scale(w)).sign() >= 0
            for j in cols:
                # u_j / d_j is bounded by the complete pivot sum.
                assert (times(score, prices[j]) - Radical.scalar(caps[j])).sign() >= 0
        m += 1
        x = new
        mass = m * m if weighted else m
        yield Interval(m, roots(a / mass for a in x), best, cap, weighted, len(cols))


def example(rows, exact, q, last, title=None):
    for weighted in (False, True):
        for current in iterate(rows, q, weighted=weighted, check_steps=True):
            current.check(exact)
            if title and current.rounds in {1, 2, 3, 4, 8, 16, 64, last}:
                rule = "odd" if weighted else "unit"
                print(f"{title}  {rule:4}  {current.rounds:3}  {current.decimal()}")
            if current.rounds == last:
                break
    n = len(rows[0])
    assert (exact.square().scale(n) - current.cap.square()).sign() >= 0
    return current


def main():
    q = F(1, 2)
    for label, points in CONFIGS.items():
        rows = [
            list(row)
            for row in zip(
                *[
                    (1, T * a, T * b, (T * a) ** 2, T * T * a * b, (T * b) ** 2)
                    for a, b in points
                ]
            )
        ]
        delta = minor_table(rows, T)
        for mask in range(32):
            sub = [[row[i] for i in bits(mask)] for row in rows]
            exact = midpoint(delta, mask, q).value
            title = label + " " + str(mask) if mask in {7, 31} else None
            example(sub, exact, q, 16 if title else 3, title)
    print("Both five-point configurations, all 64 subsets including the empty set OK")
    for rows in [
        [[0, 0, 0]],
        [[0, 0, 1, 1], [T**2, 0, 0, T**4]],
        [[1, 1, T**2, T**4], [0, T**2, T, T**3], [T, T**3, 0, 1]],
        [[1, 1 + T, T**2], [T, T + T**2 + T**7, T**3]],
        [[T**9, T**8, 0], [0, T**4, T**2], [T**2, T**4, 1]],
    ]:
        d = minor_table(rows, T)
        for discount in (F(1, 3), F(2, 3)):
            exact = midpoint(d, (1 << len(rows[0])) - 1, discount).value
            example(rows, exact, discount, 6)
    print(
        "10 independent exact tests on zero, rectangular, dependent and cancelling inputs OK"
    )
    # Three disjoint row supports with a zero column. No enumeration of
    # subsets is used for the 22-column example.
    sizes = [7, 6, 8]
    rows = [
        [(T**i if i == a else 0) for i, n in enumerate(sizes) for _ in range(n)] + [0]
        for a in range(len(sizes))
    ]
    exact = roots(n * q**i for i, n in enumerate(sizes))
    print("22 columns, independent formula", exact)
    example(rows, exact, q, 32, "blocks")


if __name__ == "__main__":
    main()
