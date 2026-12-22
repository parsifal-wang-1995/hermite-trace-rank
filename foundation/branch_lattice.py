"""Exact midpoint optimization for multiplication on a normal curve.

Use the original branch basis, ordered by branch and then by power,
with one residue coordinate per power. The table is the least order
of a minor on each set of columns of the unshifted matrix, indexed by
bit masks. Orders are integral in base units. The discount q is per
unit on the common splitting disk, so q**lcm(e) = exp(-2s).

The solver visits possible orders of elimination. It is for small
ranks. It uses rational arithmetic on squared prices and the exact
radical comparison from the shared lab.
"""

import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "invariants" / "lab"))
from placed import roots


@dataclass(frozen=True)
class Solution:
    """Free gauge chosen so the Smith sum equals the reciprocal charge."""

    squared_prices: tuple[Q, ...]
    pivot_order: tuple[int, ...]

    @property
    def value(self):
        return roots(1 / x for x in self.squared_prices)


def _merge(groups, i, j, k):
    """Impose y_i = q**k y_j, adding a single edge to the active forest."""
    a = next(u for u in groups if i in u)
    b = next(u for u in groups if j in u)
    if a is b:
        return None
    d = a[i] - b[j] - k
    joined = {**a, **{r: h + d for r, h in b.items()}}
    return sorted([u for u in groups if u is not a and u is not b] + [joined], key=min)


def _candidates(q, weights, inequalities):
    """Find the best stationary points on the faces of a pivot cone.

    The constraints are y_i >= q**k y_j. If a stationary point on the
    current subspace violates some constraints, a constrained minimum on
    this subspace must make at least one of those constraints tight.
    Otherwise moving a little toward the stationary point improves the
    objective while preserving feasibility.
    """
    n = len(weights)
    seen = set()

    def visit(groups):
        signature = tuple(tuple(sorted(group.items())) for group in groups)
        if signature in seen:
            return
        seen.add(signature)
        p = [None] * n
        for group in groups:
            a = sum(weights[i] * q**k for i, k in group.items())
            b = sum(q ** (-k) for k in group.values())
            for i, k in group.items():
                p[i] = (b / a) * q ** (2 * k)
        bad = [(i, j, k) for i, j, k in inequalities if p[i] < q ** (2 * k) * p[j]]
        if not bad:
            yield tuple(p)
            return
        children = []
        for i, j, k in bad:
            new = _merge(groups, i, j, k)
            if new is None:
                # The violated ratio is already fixed by earlier equalities.
                return
            children.append(new)
        for child in children:
            yield from visit(child)

    yield from visit([{i: 0} for i in range(n)])


def _region(delta, order, shifts, ramification, base):
    """Return the pivot weights and the strongest pairwise inequalities."""
    prefix = 0
    n = len(order)
    weights = [0] * n
    inequalities = {}
    for i, j, d in base:
        inequalities[i, j] = min(d, inequalities.get((i, j), d))

    def increment(i):
        return ramification * (delta[prefix | (1 << i)] - delta[prefix]) + shifts[i]

    for pos, i in enumerate(order):
        h = increment(i)
        weights[i] = h
        for j in order[pos + 1 :]:
            k = increment(j) - h
            inequalities[i, j] = min(k, inequalities.get((i, j), k))
        prefix |= 1 << i
    return tuple(weights), tuple(sorted((i, j, k) for (i, j), k in inequalities.items()))


def branch_midpoint(delta, e, q, *, split=False):
    """Optimize before splitting or on the fully split normalization.

    delta may come from any full lattice in the product of the branch
    fields. For split=True the powers are first shifted by j/e_g, then
    all prices within one branch are required to be equal.
    """
    e = tuple(e)
    if not e or any(not isinstance(x, int) or x < 1 for x in e):
        raise ValueError("Expected positive branch degrees")
    q = Q(q)
    n = sum(e)
    if not 0 < q < 1:
        raise ValueError("The discount must lie strictly between zero and one")
    if (
        set(delta) != set(range(1 << n))
        or delta[0] != 0
        or not all(isinstance(x, int) for x in delta.values())
    ):
        raise ValueError("Provide the complete, integral base-order table of a full lattice")
    r = lcm(*e)
    base = []
    shifts = []
    for size in e:
        start = len(shifts)
        shifts.extend(r * j // size if split else 0 for j in range(size))
        if size > 1:
            base.extend((j, j + 1, 0) for j in range(start, start + size - 1))
            base.append((start + size - 1, start, 0 if split else r))
    best = None
    for order in permutations(range(n)):
        exponents, edges = _region(delta, order, shifts, r, base)
        weights = tuple(q**k for k in exponents)
        for p in _candidates(q, weights, edges):
            if best is not None and p == best.squared_prices:
                continue
            trial = Solution(p, order)
            if best is None or (trial.value - best.value).sign() < 0:
                best = trial
    if best is None:
        raise ValueError("No feasible pivot order. Check the integral minor table.")
    return best
