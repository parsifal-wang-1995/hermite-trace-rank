"""Exact three-site contributions from a finite principal partition.

Input matrices have entries in QQ[t]. By default both discounts equal
q, corresponding to the midpoint. The output is a list of rationals x.
For general discounts q and s = q**b, the contribution is x**(b/(1+b)).
The output in the midpoint case is the list of squared contributions.

No minor table or enumeration of subsets is needed by shares(). The
reference tests below use an independently computed minor table.
The polynomial time theorem uses strongly polynomial submodular
minimization. This implementation uses an exact Wolfe oracle with
rational optimality checks instead. See the paper for that distinction.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from five_points import CONFIGS
from pivot_iteration import T, finite_order
from placed import bits, certify, midpoint, minor_table
from sympy import QQ, Poly


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), F(0))


def affine_weights(vertices):
    """Project zero onto an affinely independent rational simplex's affine hull."""
    v0 = vertices[0]
    directions = [tuple(a - b for a, b in zip(v, v0)) for v in vertices[1:]]
    M = [[dot(x, y) for y in directions] + [-dot(x, v0)] for x in directions]
    # The Gram matrix is positive definite, so every pivot exists.
    for j, row in enumerate(M):
        diag = row[j]
        assert diag > 0
        row[:] = [a / diag for a in row]
        for i, r in enumerate(M):
            if i != j and r[j]:
                r[:] = [a - r[j] * b for a, b in zip(r, row)]
    weights = [r[-1] for r in M]
    return [1 - sum(weights), *weights]


def least_minimum(n: int, fun: Callable[[int], F]) -> int:
    """Minimize a submodular function by exact minimum-norm bases.

    The function accepts sets as bit masks. At exit a convex combination
    of greedy bases supplies a lower bound equal to the reported value.
    Strictly negative coordinates give the inclusion-minimal minimizer.
    """
    origin = fun(0)

    def greedy(x):
        b = [F(0)] * n
        s, v = 0, origin
        for i in sorted(range(n), key=x.__getitem__):
            s |= 1 << i
            a = fun(s)
            b[i], v = a - v, a
        return tuple(b)

    vertices = [greedy([F(0)] * n)]
    lam = [F(1)]
    x = vertices[0]
    while True:
        s = sum(1 << i for i, w in enumerate(x) if w < 0)
        lower = origin + sum(w for w in x if w < 0)
        if fun(s) == lower:
            assert min(lam) > 0 and sum(lam) == 1
            assert x == tuple(dot(lam, z) for z in zip(*vertices))
            return s
        v = greedy(x)
        prev = dot(x, x)
        assert dot(x, v) < prev
        vertices.append(v)
        lam.append(F(0))
        while True:
            y = affine_weights(vertices)
            if min(y) > 0:
                lam = y
                break
            t = min(a / (a - b) for a, b in zip(lam, y) if b <= 0 and a > b)
            assert 0 < t <= 1
            lam = [(1 - t) * a + t * b for a, b in zip(lam, y)]
            assert min(lam) == 0
            vertices = [v for v, w in zip(vertices, lam) if w]
            lam = [w for w in lam if w]
        x = tuple(dot(lam, z) for z in zip(*vertices))
        assert dot(x, x) < prev


class MatrixMass:
    """Weighted elimination with integral pivots, cached by the pivot labels."""

    def __init__(self, rows, q):
        if not rows or len({len(r) for r in rows}) != 1:
            raise ValueError("Supply a rectangular matrix with at least one row")
        self.q = q
        self.total = len(rows[0])
        M = [[Poly(x, T, domain=QQ) for x in row] for row in rows]
        self.cols = [j for j in range(self.total) if any(not r[j].is_zero for r in M)]
        self.n = len(self.cols)
        M = [[r[j] for j in self.cols] for r in M]
        self.states = {0: (M, Poly(1, T, domain=QQ))}
        self.orders = {}
        self.cache = {}
        self.bound = 0
        if not self.n:
            return
        # Full column rank allows a sharper bound by deleting one column.
        r, full = self.minor_order((1 << self.n) - 1)
        if r == self.n:
            self.bound = max(
                full - self.minor_order(((1 << r) - 1) ^ (1 << j))[1] for j in range(r)
            )
        else:
            self.bound = r * max(f.degree() for row in M for f in row if not f.is_zero)

    def candidates(self, mask):
        if mask not in self.orders:
            rows, den = self.states[mask]
            shift = finite_order(den)
            pivots = {}
            for j in bits(((1 << self.n) - 1) ^ mask):
                search = [
                    (finite_order(row[j]), i)
                    for i, row in enumerate(rows)
                    if not row[j].is_zero
                ]
                if search:
                    val, i = min(search)
                    assert val >= shift
                    pivots[j] = (val - shift, i)
            self.orders[mask] = pivots
        return self.orders[mask]

    def next_mask(self, mask, j):
        # Project through the saturated span of the chosen columns. The
        # remaining minimum orders depend only on their set, not the path.
        dest = mask | (1 << j)
        if dest not in self.states:
            rows, den = self.states[mask]
            i = self.candidates(mask)[j][1]
            row = rows[i]
            pivot = row[j]
            left = tuple(bits(((1 << self.n) - 1) ^ dest))
            self.states[dest] = (
                [
                    {k: (pivot * r[k] - r[j] * row[k]).exquo(den) for k in left}
                    for l, r in enumerate(rows)
                    if l != i
                ],
                pivot,
            )
        return dest

    def minor_order(self, subset):
        mask, order = 0, 0
        for j in bits(subset):
            if j in self.candidates(mask):
                order += self.candidates(mask)[j][0]
                mask = self.next_mask(mask, j)
        return mask.bit_count(), order

    def __call__(self, h):
        off = min(h)
        key = tuple(v - off for v in h)
        if key not in self.cache:
            mask, value = 0, F(0)
            while pivots := self.candidates(mask):
                j = min(pivots, key=lambda k: (pivots[k][0] - key[k], k))
                d = pivots[j][0]
                assert 0 <= d <= self.bound
                value += self.q ** (d - key[j])
                mask = self.next_mask(mask, j)
            self.cache[key] = value
        return self.cache[key] * self.q ** (-off)


@dataclass
class Stats:
    radius: int
    cuts: int = 0
    subproblems: int = 0
    calls: int = 0
    distinct_prices: int = 0


class Principal:
    def __init__(self, M, s, radius, counts=None):
        self.M = M
        self.n = M.n
        self.counts = tuple(counts) if counts is not None else (1,) * M.n
        if len(self.counts) != M.n or any(
            type(c) is not int or c < 1 for c in self.counts
        ):
            raise ValueError(
                "Positive integer multiplicities are required for all active columns."
            )
        self.scale = (1 / M.q - 1) / (1 - s)
        self.s = s
        self.low = (-radius,) * self.n
        self.high = (radius,) * self.n
        self.stats = Stats(radius)
        self.table = {}

    def point(self, h):
        if h not in self.table:
            self.stats.calls += 1
            self.table[h] = (
                self.M(h),
                self.scale
                * sum(c * self.s**k for c, k in zip(self.counts, h, strict=True)),
            )
        return self.table[h]

    def cost(self, h, alpha):
        mass, charge = self.point(h)
        return mass + alpha * charge

    def minimize(self, lo, hi, alpha):
        """Inclusion-minimal minimizer by adjacent simultaneous moves."""
        h = lo
        while h != hi:
            active = [i for i in range(self.n) if h[i] < hi[i]]

            def advance(mask, h=h, active=active):
                v = list(h)
                for j in bits(mask):
                    v[active[j]] += 1
                return tuple(v)

            def test(mask, advance=advance):
                return self.cost(advance(mask), alpha)

            self.stats.subproblems += 1
            move = least_minimum(len(active), test)
            if not move:
                break
            new = advance(move)
            assert self.cost(new, alpha) < self.cost(h, alpha)
            h = new
        return h

    def central(self):
        """Principal partition by successive splits, skipping irrelevant blocks."""
        slopes = [None] * self.n
        pending = [(self.low, self.high)]
        while pending:
            lo, hi = pending.pop()
            targets = [i for i in range(self.n) if lo[i] < 1 <= hi[i]]
            if not targets:
                continue
            self.stats.cuts += 1
            m0, c0 = self.point(lo)
            m1, c1 = self.point(hi)
            alpha = (m1 - m0) / (c0 - c1)
            assert alpha >= 0
            v = self.minimize(lo, hi, alpha)
            if v == lo:
                for i in targets:
                    assert slopes[i] is None
                    slopes[i] = alpha
            else:
                assert v != hi and self.cost(v, alpha) < self.cost(lo, alpha)
                pending.extend(((lo, v), (v, hi)))
        self.stats.distinct_prices = len(self.M.cache)
        assert all(x is not None and x >= 0 for x in slopes)
        return slopes


def shares(rows, q=F(1, 2), s=None, counts=None):
    """Return x_i and counts. Each contribution is x_i**a.

    The two rational discounts satisfy s = q**(a/(1-a)), 0<a<1.
    Zero columns get zero. With positive multiplicities the returned
    entries are per copy, so the total at s=q is sum_i counts[i]*sqrt(x_i).
    """
    q = F(q)
    s = q if s is None else F(s)
    if not (0 < q < 1 and 0 < s < 1):
        raise ValueError("Both discounts must lie strictly between zero and one")
    M = MatrixMass(rows, q)
    x = [F(0)] * M.total
    if counts is None:
        counts = [1] * M.total
    if len(counts) != M.total or any(type(c) is not int or c < 1 for c in counts):
        raise ValueError(
            "Positive integer multiplicities are required for every input column."
        )
    grid = Principal(M, s, M.n * M.bound + 1, [counts[j] for j in M.cols])
    if M.n:
        for j, value in zip(M.cols, grid.central(), strict=True):
            assert value > 0
            x[j] = value
    return x, grid.stats


def check_matrix(rows, q, *, name=None):
    x, stats = shares(rows, q)
    d = minor_table(rows, T)
    mask = (1 << len(x)) - 1
    cert = certify(d, mask, q, {j: v for j, v in enumerate(x) if v})
    assert cert is not None, (d, x, q)
    if len(x) <= 4:
        assert cert.value == midpoint(d, mask, q).value
    if name:
        print(f"{name} q={q}, x={list(map(str, x))}  {stats}")
    return x


def small_grids():
    # Verify both the submodular minimizer and the smaller-at-a-tie rule.
    for rows in ([[1, 1, 1]], [[1, 1, 0], [0, T, 1]], [[1, T, T**2], [T, 1, 1]]):
        M = MatrixMass(rows, F(3, 4))
        grid = Principal(M, F(3, 4), 2)
        states = list(product(range(-2, 3), repeat=M.n))
        for alpha in (F(0), F(1, 5), F(2, 3), F(3, 4), F(1), F(4)):
            h = grid.minimize(grid.low, grid.high, alpha)
            costs = [(grid.cost(k, alpha), k) for k in states]
            v = min(costs)[0]
            assert h == tuple(map(min, zip(*(k for score, k in costs if score == v))))
    print("18 small grid minima and all ties checked by full enumeration")


def main():
    small_grids()
    for name, points in CONFIGS.items():
        rows = [
            list(row)
            for row in zip(
                *[
                    (1, T * a, T * b, (T * a) ** 2, T * T * a * b, (T * b) ** 2)
                    for a, b in points
                ]
            )
        ]
        for mask in range(32):
            sub = [[r[i] for i in bits(mask)] for r in rows]
            check_matrix(
                sub, F(1, 2), name=f"{name} {mask}" if mask in (7, 31) else None
            )
    print("All 64 labelled restrictions pass the independent active-minor test")
    for q in (F(1, 7), F(2, 3), F(999, 1000)):
        check_matrix([[1, 1, 1], [0, T**3, 0], [0, 0, T]], q, name="three columns")
        check_matrix([[1, 1, 1, 0], [0, T**2, T, 0]], q)
        check_matrix([[1, 1 + T, T**2], [T, T + T**2 + T**7, T**3]], q)
        check_matrix([[0, 0]], q)
        # The one-row formula for all interior sites, including a=1/3,2/3.
        for q0, s in ((q, q * q), (q * q, q)):
            x, _ = shares([[1, T, T**3, T**4]], q0, s)
            powers = [0, 1, 3, 4]
            assert x == [(q0 * s) ** d / sum(s**e for e in powers) for d in powers]
    print("Rectangular, degenerate and off-midpoint inputs at three discounts OK")
    # A nonuniform many-column instance where no minor table is constructed.
    sizes = (3, 7, 11)
    rows = [
        [int(i == k) for i, n in enumerate(sizes) for _ in range(n)]
        for k in range(len(sizes))
    ]
    x, stats = shares(rows, F(999, 1000))
    assert x == [F(1, b) for b in sizes for _ in range(b)]
    print("21 columns at q=999/1000, three exact densities", stats)


if __name__ == "__main__":
    main()
