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
        return (
            2 * self.scale
            + 2 * self.plane_depth
            + sum(d for pair, d in self.extra.items() if i in pair)
        )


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


@dataclass(frozen=True)
class Test:
    """Positive two-entry membership on (k,-k,l,i,j) over a splitting disk."""

    i: int
    j: int
    k: int
    l: int
    di: Q
    dj: Q

    def query(self, ramification):
        """Return the five labels and the last two row exponents in integer units."""
        if not isinstance(ramification, int) or ramification <= 0:
            raise ValueError("A positive integral ramification is required.")
        orders = [ramification * d for d in (self.di, self.dj)]
        if any(n.denominator != 1 for n in orders):
            raise ValueError("Use a common splitting disk.")
        return (self.k, -self.k, self.l, self.i, self.j), tuple(int(n) - 1 for n in orders)


@dataclass(frozen=True)
class Plan:
    ramification: int
    tests: tuple
    outcomes: dict

    def queries(self):
        return [probe.query(self.ramification) for probe in self.tests]

    def select(self, answers):
        """Return (OddClass, eight indices) for the given boolean answers."""
        bits = tuple(answers)
        if bits not in self.outcomes:
            raise ValueError("Inconsistent answers for these heights.")
        return self.outcomes[bits]


def plan_orders(heights, gaps, possible=None):
    """Choose zero, one or two tests using just orders, including exact ties.

    'possible' may restrict class names, for example using the central cubic.
    A zero pair always has both label assignments. Labels are the four
    nonnegative representatives in order, and -k denotes the opposite of k.
    A complete pair is always identifiable without knowing ambiguous pairings.
    """
    return _prepare(classify_orders(heights, gaps), gaps[1] is None or gaps[1] == inf, possible)


def plan(heights, possible=None):
    """Prepare from ordered rational polynomials, after centering and taking magnitudes."""
    return _prepare(classify(heights), sp.expand(heights[2] - heights[1]) == 0, possible)


def _prepare(all_cases, middle_tie, possible):
    by_name = {p.name: p for p in all_cases}
    names = set(by_name) if possible is None else set(possible)
    if not names or not names <= by_name.keys():
        raise ValueError("No such compatible class for these heights.")
    choices = [
        (p, p.indices(i))
        for p in all_cases
        if p.name in names
        for i in ([1, 2] if p.name == "Zero" else [1])
    ]
    base = lcm(*(p.sheet_ramification for p, _ in choices))
    if len(choices) == 1:
        return Plan(base, (), {(): choices[0]})

    costs = {p.name: tuple([Q(0)] + [p.deletion(i) for i in range(1, 5)]) for p in all_cases}

    def probe(name, i, j, k):
        (l,) = {1, 2, 3, 4} - {i, j, k}
        return Test(i, j, k, l, costs[name][i], costs[name][j])

    if "Lower" not in by_name:
        tests = (probe("Zero" if "Zero" in names else "Both", 1, 3, 4 if middle_tie else 2),)
    elif costs["Lower"] == costs["Upper"]:
        tests = (probe("Lower", 1, 3, 4), probe("Upper", 4, 3, 1))
    elif middle_tie:
        i, k = (4, 1) if costs["Lower"][1] > costs["Upper"][1] else (1, 4)
        tests = tuple(probe(p, i, 3, k) for p in ("Lower", "Upper"))
    else:
        tests = tuple(probe(p, 1, 4, 2) for p in ("Lower", "Upper"))

    def predicted(test, p, indices):
        d = costs[p.name]
        u, v = test.di - d[test.i], test.dj - d[test.j]
        if u == v == 0:
            return indices[test.i - 1] % 2 != indices[test.j - 1] % 2
        if u != v and min(u, v) <= 0:
            return False
        raise ArithmeticError("The unequal exponents do not force rejection.")

    results = {tuple(predicted(q, *answer) for q in tests): answer for answer in choices}
    if len(results) != len(choices):
        raise ArithmeticError("Tests did not separate the candidates.")
    if len(choices) == 2 and len(tests) == 2:
        first, last = results
        j = min(
            (j for j in range(2) if first[j] != last[j]),
            key=lambda j: lcm(base, tests[j].di.denominator, tests[j].dj.denominator),
        )
        tests = (tests[j],)
        results = {(bits[j],): answer for bits, answer in results.items()}
    base = lcm(base, *(d.denominator for q in tests for d in (q.di, q.dj)))
    return Plan(base, tests, results)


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
        prepared = plan(heights)
        print("Tests at ramification", prepared.ramification, prepared.queries())
        print("Answers", {bits: pair[0].name for bits, pair in prepared.outcomes.items()})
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
