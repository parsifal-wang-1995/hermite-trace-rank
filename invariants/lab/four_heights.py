"""Inverse data for four real critical values of a D4 germ.

Use increasing height labels 1, 2, 3, 4 for t positive. The input to
classify is the three consecutive gap orders. Use None for identical
height germs. All reported orders are in original parameter units.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import inf, lcm

from sympy import Poly, Symbol, prod, sympify


def inverse_polynomial(heights):
    """Affine chart of the ninth-degree equation, centered automatically.

    For four distinct heights the omitted projective root occurs precisely
    when the affine polynomial has degree eight. The variable is the offset
    from the mean of the four heights.
    """
    h = tuple(map(sympify, heights))
    if len(h) != 4 or len(set(h)) != 4:
        raise ValueError("Four distinct heights required for the projective equation")
    z = Symbol("z")
    mean = sum(h)/4
    p = Poly(prod(z-a+mean for a in h), z)
    return (2*p*p.diff().diff()-p.diff()**2)**2-64*p**3


@dataclass(frozen=True)
class CriticalClass:
    """One real class and its analytic and split ramification indices."""
    extrema: tuple
    base_depth: Q
    extra: dict
    potential_ramification: int
    sheet_ramification: int

    def indices(self):
        return tuple(({1: 0, 4: 2}[i] if i in self.extrema else 1) for i in range(1, 5))

    def jacobian_orders(self):
        return tuple(2*self.base_depth+sum(v for edge, v in self.extra.items() if i in edge)
                     for i in range(1, 5))

    def colength(self, labels):
        s = frozenset(labels)
        if not s.issubset(range(1, 5)):
            raise ValueError("Labels must be in 1,2,3,4")
        return (self.base_depth*(0, 0, 1, 2, 4)[len(s)]
                + sum(v for edge, v in self.extra.items() if s.issuperset(edge)))

    def table(self):
        return {s: self.colength(s) for k in range(1, 5)
                for s in combinations(range(1, 5), k)}


def classify(gaps):
    """Return all classes after finite ramification, with sharp descent tests."""
    orders = tuple(inf if v is None else v for v in gaps)
    if len(orders) != 3 or any(v != inf and (not isinstance(v, int) or v <= 0)
                               for v in orders):
        raise ValueError("Use positive integer gap orders, or None for a persistent tie")
    r = min(orders)
    if r == inf:
        return []
    base = Q(r, 3)
    groups = [[1]]
    for j, v in enumerate(orders, 2):
        if v == r:
            groups.append([])
        groups[-1].append(j)

    def build(extrema):
        extra = {pair: Q(0) for pair in combinations(range(1, 5), 2)}
        analytic = [base]
        for group in groups:
            if len(group) == 1 or set(group).isdisjoint(extrema):
                continue
            labels = group if group[0] == 1 else group[::-1]
            i, j = labels[:2]
            a = orders[min(i, j)-1]
            if len(group) == 2:
                depth = Q(a-r, 3)
                analytic.append(depth)
                extra[tuple(sorted(group))] = depth
                continue
            k = labels[2]
            b = orders[min(j, k)-1]
            u = min(a, b)
            depth = Q(u-r, 4)
            for pair in combinations(group, 2):
                extra[pair] = depth
            near = depth+Q(a-u, 3)
            extra[tuple(sorted((i, j)))] = near
            if b == inf:
                analytic.append(2*depth)
            else:
                analytic.extend([depth, near])
        potential = lcm(*(z.denominator for z in analytic))
        split = lcm(potential, *(z.denominator for z in extra.values()))
        return CriticalClass(extrema, base, extra, potential, split)

    return [build(ex) for ex in [(1,), (4,), (1, 4)]
            if all(orders[0 if i == 1 else 2] < inf for i in ex)]


if __name__ == "__main__":
    for data in [(3, 3, 3), (6, 3, 6), (2, 2, 1), (5, None, 3)]:
        print("Gap orders", data)
        for case in classify(data):
            print("indices", case.indices(), "potential and sheet ramification",
                  case.potential_ramification, case.sheet_ramification,
                  "full colength", case.colength(range(1, 5)))
