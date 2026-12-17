"""Finite tests for sparse real torus systems. Only integers and rationals.

The test is sufficient. If it covers less than the BKK bound, the returned
lower counts remain valid but the total real count is left undecided.
See the accompanying proof for the logarithmic boxes and the sign formulas.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from operator import index

import sympy as sp


def bits_rank(rows):
    """Binary elimination on nonnegative integer bit masks."""
    pivots = {}
    for row in rows:
        if row < 0:
            raise ValueError("Use nonnegative bit masks")
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def binary_count(rows, rhs, n):
    """Number of solutions of a binary linear system, including singular cases."""
    rows, rhs = tuple(rows), tuple(rhs)
    if len(rows) != len(rhs) or any(b not in (0, 1) for b in rhs):
        raise ValueError("One bit on the right per row is required")
    if n < 0 or any(a < 0 or a >> n for a in rows):
        raise ValueError("A row is incompatible with the number of unknowns")
    r = bits_rank(rows)
    aug = bits_rank(x | (b << n) for x, b in zip(rows, rhs))
    return 0 if r != aug else 1 << (n - r)


def _mask(row):
    return sum((int(entry) % 2) << j for j, entry in enumerate(row))


def _rational(x):
    if isinstance(x, (float, sp.Float)):
        raise TypeError("Use exact rationals, e.g. Fraction(1, 10)")
    return Q(x)


def _validated(system):
    polys = []
    for row in system:
        poly = {}
        for a, c in row.items():
            value = _rational(c)
            if value:
                poly[tuple(index(v) for v in a)] = value
        polys.append(poly)
    if not polys or any(not p for p in polys):
        raise ValueError("Supply one or more nonzero polynomials")
    if any(len(a) != len(polys) for p in polys for a in p):
        raise ValueError("Expected n polynomials in n variables")
    return tuple(polys)


def _difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def _root_upper(x, d, bits=64):
    """An upper bound for x**(1/d), with error at most 2**(-bits)."""
    if d == 1:
        return x
    k = x.numerator << (d * bits)
    q, rem = divmod(k, x.denominator)
    floor, exact = sp.integer_nthroot(q, d)
    return Q(floor + int(bool(rem) or not exact), 1 << bits)


def _generic_cell(Einv, labels, pairs, supports):
    """Positive slack for the independent lifting h_j=t^j, t -> 0+."""
    for i, (a, b) in enumerate(pairs):
        for point in supports[i]:
            if point in (a, b):
                continue
            # Slack = h_point - h_a - (point-a) E^{-1} (h_b-h_a).
            slack = Counter({labels[i, point]: 1, labels[i, a]: -1})
            z = sp.Matrix([_difference(point, a)]) * Einv
            for j, (c, d) in enumerate(pairs):
                slack[labels[j, d]] -= z[j]
                slack[labels[j, c]] += z[j]
            first = min(k for k, v in slack.items() if v)
            if slack[first] < 0:
                return False
    return True


def _box_bound(system, pairs, adj, det, scale):
    """Upper bounds using whichever of the two anchors is better in each row."""
    ratios = [abs(p[a] / p[b]) for p, (a, b) in zip(system, pairs)]
    bounds = []
    for p, (a, b) in zip(system, pairs):
        other = [u for u in p if u not in (a, b)]
        best = None
        for anchor in (a, b):
            total = Q(0)
            for u in other:
                z = sp.Matrix([_difference(u, anchor)]) * adj
                powers = [int(j) for j in z]  # det * (u-anchor) E^{-1}
                val = abs(p[u] / p[anchor]) ** det
                val *= prod(q**j for q, j in zip(ratios, powers))
                val *= scale ** sum(abs(j) for j in powers)
                total += _root_upper(val, det)
                if total >= 1 - 1 / scale:
                    break
            best = total if best is None else min(best, total)
        if best >= 1 - 1 / scale:
            return None
        bounds.append(best)
    return tuple(bounds)


@dataclass(frozen=True)
class Cell:
    pairs: tuple
    volume: int
    rows: tuple[int, ...]  # exponent rows modulo 2
    signs: tuple[int, ...]  # endpoint masks in the global coefficient list
    scale: Q
    bounds: tuple[Q, ...]

    def count(self, negative):
        """Return counts in the real and positive tori for a coefficient sign mask."""
        rhs = tuple(1 ^ ((mask & negative).bit_count() % 2) for mask in self.signs)
        return binary_count(self.rows, rhs, len(self.rows)), int(not any(rhs))


@dataclass(frozen=True)
class Certificate:
    labels: tuple
    negative: int
    mixed_volume: int
    cells: tuple[Cell, ...]

    @property
    def covered(self):
        return sum(cell.volume for cell in self.cells)

    @property
    def complete(self):
        return self.mixed_volume > 0 and self.covered == self.mixed_volume

    def lower_counts(self, negative=None):
        """Guaranteed simple real torus roots and positive roots."""
        if negative is None:
            negative = self.negative
        if negative < 0 or negative >> len(self.labels):
            raise ValueError("Invalid coefficient sign mask")
        answers = [cell.count(negative) for cell in self.cells]
        return sum(x for x, _ in answers), sum(y for _, y in answers)

    def counts(self, negative=None):
        """Exact counts, or None when the test is inconclusive."""
        return self.lower_counts(negative) if self.complete else None

    def walsh(self):
        """R(s) = sum_M coeff[M] * (-1)^popcount(M & s), for independent signs."""
        if not self.complete:
            raise ValueError("Need a complete certificate")
        coeff = Counter()
        for cell in self.cells:
            for subset in range(1 << len(cell.rows)):
                parity = mask = 0
                for j, row in enumerate(cell.rows):
                    if subset >> j & 1:
                        parity ^= row
                        mask ^= cell.signs[j]
                if parity == 0:
                    coeff[mask] += (-1) ** subset.bit_count()
        return dict(coeff)

    def mean_variance(self):
        """First two moments, without enumerating the coefficient signs."""
        if not self.complete:
            raise ValueError("Need a complete certificate")
        variance = 0
        for c, d in product(self.cells, repeat=2):
            common = [r for r, a, b in zip(c.rows, c.signs, d.signs) if a == b]
            variance += (1 << (len(common) - bits_rank(common))) - 1
        return len(self.cells), variance

    def moment(self, k):
        """kth raw moment by stacking the binary tests with shared sign bits."""
        k = index(k)
        if k < 0 or not self.complete:
            raise ValueError("Need k >= 0 and a complete certificate")
        m = len(self.labels)
        n = len(self.cells[0].rows)
        answer = 0
        for cells in product(self.cells, repeat=k):
            rows = [
                sign | (row << (m + n * i))
                for i, cell in enumerate(cells)
                for row, sign in zip(cell.rows, cell.signs)
            ]
            answer += binary_count(rows, [1] * len(rows), m + n * k)
        return Q(answer, 1 << m)

    def fully_real_signs(self):
        """Count coefficient sign assignments for which every root is real."""
        if not self.complete:
            raise ValueError("Need a complete certificate")
        for c in self.cells:
            if c.volume != 1 << (len(c.rows) - bits_rank(c.rows)):
                return 0
        # A mask with 2k endpoints has right hand side k mod 2.
        masks = tuple(m for m in self.walsh() if m)
        return binary_count(
            masks, [(m.bit_count() // 2) % 2 for m in masks], len(self.labels)
        )


def certify(system, scales=(2, Q(7, 4), Q(3, 2), Q(5, 4))):
    """A finite sufficient test for all sign choices at given magnitudes.

    Input is a list of dictionaries {exponent tuple: nonzero rational}.
    Laurent exponents are allowed. Scales are rationals in (1,2].
    The mixed volume is computed independently with a symbolic fine lifting.
    The enumeration of candidate pairs is intended for small supports.
    """
    polys = _validated(system)
    scales = tuple(map(_rational, scales))
    if not scales or any(not 1 < s <= 2 for s in scales):
        raise ValueError("Supply at least one rational scale in (1,2]")
    supports = tuple(tuple(sorted(p)) for p in polys)
    labels = {
        (i, a): k
        for k, (i, a) in enumerate((i, a) for i, A in enumerate(supports) for a in A)
    }
    negative = sum(1 << k for (i, a), k in labels.items() if polys[i][a] < 0)
    cells, mv = [], 0
    for pairs in product(*(combinations(A, 2) for A in supports)):
        E = sp.Matrix([_difference(b, a) for a, b in pairs])
        det = abs(int(E.det()))
        if not det:
            continue
        Einv = E.inv()
        if _generic_cell(Einv, labels, pairs, supports):
            mv += det
        adj = det * Einv
        for scale in scales:
            bounds = _box_bound(polys, pairs, adj, det, scale)
            if bounds is None:
                continue
            rows = tuple(_mask(row) for row in E.tolist())
            signs = tuple(
                (1 << labels[i, a]) | (1 << labels[i, b])
                for i, (a, b) in enumerate(pairs)
            )
            cells.append(Cell(pairs, det, rows, signs, scale, bounds))
            break
    result = Certificate(tuple(labels), negative, mv, tuple(cells))
    if result.covered > mv:
        raise ArithmeticError("Disjoint cells cannot exceed the mixed volume")
    return result
