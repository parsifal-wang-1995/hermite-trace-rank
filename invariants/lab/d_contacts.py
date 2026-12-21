"""Contacts of all-real D_n arcs from the ordered critical heights.

Labels are zero-based in position order. The p-th gap (index p-1) crosses
the pole. None there means a vertical pair of saddles at the same height.
Use the same equality label at all occurrences of a repeated height germ.
Input orders are in the original disk units. See the statistics chapter.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations
from math import lcm


def _invert(g, pole, vertical):
    """Recurse on contiguous vertex sets [lo,hi] after subtracting outside depth."""
    out = [None] * len(g)

    def visit(lo, hi, height, contact):
        if lo == hi:
            return
        correction = int(lo <= pole <= hi) if vertical else 2 * int(lo <= pole < hi)
        level = min(g[lo:hi])
        depth = contact + Q(level - height, hi - lo + 2 - correction)
        child = lo
        for i in range(lo, hi):
            if g[i] == level:
                out[i] = depth
                visit(child, i, level, depth)
                child = i + 1
        visit(child, hi, level, depth)

    visit(0, len(g), 0, Q(0))
    return tuple(out)


@dataclass(frozen=True)
class Contacts:
    n: int
    p: int
    vertical: bool
    gaps: tuple
    depths: tuple
    beta_half: Q
    sheet_cover: int
    model_cover: int
    opposite_permutation: tuple

    def slot(self, i):
        """Collapse the two labels at the vertical pair if present."""
        return i - int(self.vertical and i >= self.p)

    def x_contact(self, i, j):
        a, b = sorted((self.slot(i), self.slot(j)))
        if a == b:
            raise ValueError("The two x coordinates are identical.")
        return min(self.gaps[a:b])

    def colength(self, labels):
        labels = tuple(labels)
        if len(set(labels)) != len(labels) or not set(labels) <= set(range(self.n)):
            raise ValueError("Specify a subset of the zero-based labels.")
        special = (self.p - 1, self.p) if self.vertical else ()
        others = [i for i in labels if i not in special]
        w = sum((self.depths[i] for i in others), Q(0))
        v = sum((self.x_contact(i, j) for i, j in combinations(others, 2)), Q(0))
        if not self.vertical:
            return v + min(0, self.beta_half - w)
        return (v, v + min(w, self.beta_half), v + w + self.beta_half)[len(labels) - len(others)]

    def jacobian_orders(self):
        special = (self.p - 1, self.p) if self.vertical else ()
        return tuple(
            2 * self.beta_half
            if i in special
            else sum(self.x_contact(i, j) for j in range(self.n) if j != i and j not in special)
            + (self.depths[i] if self.vertical else -self.depths[i])
            for i in range(self.n)
        )

    def table(self):
        return {
            s: self.colength(s) for k in range(self.n + 1) for s in combinations(range(self.n), k)
        }

    def opposite_indices(self):
        """On the negative side of the least model cover. None denotes a nonreal point."""
        n, p = self.n, self.p
        special = (p - 1, p) if self.vertical else ()
        real = [i for i, j in enumerate(self.opposite_permutation) if i == j and i not in special]

        def order(i, j):
            if i == j:
                return 0
            return (1 if i > j else -1) * (-1) ** int(self.model_cover * self.x_contact(i, j))

        out = [None] * n
        for j, i in enumerate(sorted(real, key=cmp_to_key(order))):
            xsign = (-1 if i < p else 1) * (-1) ** int(self.model_cover * self.depths[i])
            # Sign of derivative of H or P' from the real root order.
            deriv = (-1) ** (n - p + len(real) - 1 - j)
            out[i] = int(xsign < 0) + int(deriv < 0)
        for i in special:
            if self.opposite_permutation[i] == i:
                out[i] = 1
        return tuple(out)


def inverse(gaps, p, equality=None):
    """Use adjacent gap orders already arranged according to the sign rule.

    Supply equality labels if nonconsecutive heights agree identically.
    The ordering inequalities on the actual values are a hypothesis.
    """
    n = len(gaps) + 1
    if n < 5 or not 0 < p < n:
        raise ValueError("Require n >= 5 and 0 < p < n.")
    edge = p - 1
    vertical = gaps[edge] is None
    g = tuple(x for x in gaps if x is not None)
    if len(g) != n - 1 - int(vertical) or not all(isinstance(x, int) and x > 0 for x in g):
        raise ValueError("Use positive integers and allow None only at the pole.")
    if equality is None:
        equality = [i - int(vertical and i >= p) for i in range(n)]
    if len(equality) != n or any(
        (x is None) != (equality[j] == equality[j + 1]) for j, x in enumerate(gaps)
    ):
        raise ValueError("The equality labels disagree with the adjacent gaps.")
    labels = list(equality)
    if vertical:
        del labels[p]
    c = _invert(g, edge, vertical)

    def depth(i):
        if vertical:
            if i == edge:
                return None
            return min(c[min(i, edge) : max(i, edge)])
        return min(c[min(i, edge) : max(i, p)])

    w = [depth(i) for i in range(len(c) + 1)]
    eta = sum(x for x in w if x is not None) / 2
    L = lcm(*(x.denominator for x in (*c, eta)))
    base = L
    perm = list(range(n))
    if L % 2 == 0 and (vertical or int(L * eta) % 2 == 0):

        def compare(i, j):
            if i == j:
                return 0
            level = min(c[min(i, j) : max(i, j)])
            return (1 if i > j else -1) * (-1) ** int(L * level)

        order = sorted(range(len(w)), key=cmp_to_key(compare))
        if vertical:
            same = order[edge] == edge
        else:
            same = sum((i < p) != bool(int(L * x) % 2) for i, x in enumerate(w)) == p
        if same and [labels[i] for i in order] == labels:
            base = L // 2
            perm = order
            if vertical:
                pair = [edge, p] if int(L * eta) % 2 == 0 else [p, edge]
                perm = order[:edge] + pair + [i + 1 for i in order[p:]]
            assert all(perm[j] == i for i, j in enumerate(perm)), "Inconsistent tie pattern"
    if vertical:
        w.insert(p, None)
    return Contacts(n, p, vertical, c, tuple(w), eta, L, base, tuple(perm))


if __name__ == "__main__":
    for tie in (True, False):
        info = inverse([5, 5, 5, 7, 7], 1, [4, 3, 1, 2, 0, 2] if tie else None)
        print(info)
        print("Indices on the opposite side", info.opposite_indices())
