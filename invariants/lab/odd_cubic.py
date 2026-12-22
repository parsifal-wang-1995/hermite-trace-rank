"""Odd ternary cubics on a real disk.

The inputs are the four ordered nonnegative heights, after subtracting
the mean and retaining one representative of each opposite pair. Use
polynomials over the rationals in t, or classify with orders directly.
Write None for order infinity. Indices in the output are residual.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import inf, lcm

import sympy as sp
from four_heights import classify as plane

t = sp.Symbol("t")


@dataclass(frozen=True)
class OddClass:
    name: str
    scale: Q
    plane_depth: Q
    extra: dict
    potential_ramification: int
    sheet_ramification: int

    def indices(self, zero_index=1):
        """First the four chosen representatives, then their opposites."""
        if self.name == "Zero":
            if zero_index not in (1, 2):
                raise ValueError("The zero label has index one or two.")
            left = zero_index
        else:
            left = 1 if self.name in ("Lower", "Both") else 2
        I = (left, 2, 2, 2 if self.name == "Lower" else 3)
        return I + tuple(3 - j for j in I)

    def polar(self, labels):
        """Projected colength in original base units, direction labels 1 to 4."""
        S = tuple(sorted(set(labels)))
        if not set(S) <= set(range(1, 5)):
            raise ValueError("Direction labels run from 1 to 4.")
        return (0, 0, 1, 2, 4)[len(S)] * self.plane_depth + sum(
            self.extra.get(T, 0) for T in combinations(S, 2)
        )

    def orbit(self, labels):
        """Colength above a union of opposite pairs in original base units."""
        S = tuple(sorted(set(labels)))
        j = len(S)
        return 2 * self.polar(S) + (3 * j - 2 + 2 * (j == 4)) * self.scale if S else Q(0)

    def deletion(self, i):
        """The cost d_i on a five-set as in the polar conductor formula."""
        if i not in range(1, 5):
            raise ValueError("Direction labels run from 1 to 4.")
        E = {1, 2, 3, 4}
        return 2 * self.scale + self.polar(E) - self.polar(E - {i})


def decode(first_test, last_test):
    """Positive membership results comparing labels 1,4 respectively to 3."""
    return (1 if first_test else 2, 2, 2, 3 if last_test else 2)


def classify_orders(heights, gaps):
    """Four magnitude orders and three adjacent gap orders on the original base."""
    if len(heights) != 4 or len(gaps) != 3:
        raise ValueError("Expected four heights and three gaps.")
    data = tuple(inf if v is None else v for v in (*heights, *gaps))
    if any(x != inf and (not isinstance(x, int) or x <= 0) for x in data):
        raise ValueError("Use positive integral orders and None for a tie.")
    h = data[:4]
    g = data[4:]
    if any(h[i + 1] != min(h[i], g[i]) for i in range(3)):
        raise ValueError("Inconsistent orders of nonnegative increasing heights.")
    if h[1] == inf:
        return []
    r = h[-1]
    s = Q(r, 3)
    m = sum(x > r for x in h)
    if m > 2:
        return []
    if m == 0:
        names = {(1,): "Lower", (4,): "Upper", (1, 4): "Both"}
        return [
            OddClass(
                names[p.extrema],
                s,
                p.base_depth - 1,
                p.extra,
                lcm(s.denominator, p.potential_ramification),
                lcm(s.denominator, p.sheet_ramification),
            )
            for p in plane([None if x == inf else 3 + x - r for x in g])
        ]
    if g[2] == inf:
        return []
    names = ["Zero"] if h[0] == inf else ["Upper"] + (["Both"] if g[0] != inf else [])
    out = []
    for name in names:
        if m == 1:
            A = min(g[1], g[2]) - r
            a = Q(A, 4)
            b = a + Q(g[2] - r - A, 3)
            extra = {(2, 3): a, (2, 4): a, (3, 4): b}
            potential = [2 * a] if g[1] == inf else [a, b]
        else:
            a = Q(g[2] - r, 3)
            b = Q((g[0] if name == "Both" else h[1]) - r, 3)
            extra = {(1, 2): b, (3, 4): a}
            potential = [a, b]
        base = lcm(s.denominator, *(x.denominator for x in potential))
        split = lcm(base, a.denominator, b.denominator)
        out.append(OddClass(name, s, Q(0), extra, base, split))
    return out


def classify(heights):
    if len(heights) != 4:
        raise ValueError("Four nonnegative heights required.")

    def order(x):
        p = sp.Poly(x, t, domain=sp.QQ)
        if not p:
            return None
        (j,), a = p.terms()[-1]
        if j < 1 or a < 0:
            raise ValueError("Use ordered nonnegative heights vanishing at zero.")
        return int(j)

    gaps = [y - x for x, y in pairwise(heights)]
    return classify_orders([order(x) for x in heights], [order(x) for x in gaps])


def from_orbits(delta):
    """Convert union colengths to polar colengths and deletion costs."""
    E = frozenset(range(1, 5))
    s = Q(delta[frozenset([1])])
    B = {frozenset(): Q(0)}
    for j in range(1, 5):
        for labels in combinations(E, j):
            S = frozenset(labels)
            B[S] = (Q(delta[S]) - (3 * j - 2 + 2 * (j == 4)) * s) / 2
    if s <= 0 or any(B[frozenset([i])] for i in E) or min(B.values()) < 0:
        raise ValueError("Not colengths of opposite-pair unions.")
    return s, B, {i: 2 * s + B[E] - B[E - {i}] for i in E}


if __name__ == "__main__":
    for heights in ([t**3, 2 * t**3, 3 * t**3, 4 * t**3], [t**6, t**6 + t**7, t**3, 2 * t**3]):
        for case in classify(heights):
            print(
                heights,
                case.name,
                case.indices(),
                case.potential_ramification,
                case.sheet_ramification,
                "polar pair",
                case.polar([1, 2]),
            )
