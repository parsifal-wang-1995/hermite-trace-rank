"""Sharp polynomial spanning degree in a finite local algebra.

The input is a tuple of rational multiplication matrices on column vectors
and the column for the unit. The generators must lie in the maximal ideal
and the residue field must be rational. The returned generators come
from invertible changes of coordinates. This routine constructs a chart
satisfying the uniform bound. Some algebras also admit smaller charts.
"""

from dataclasses import dataclass
from itertools import combinations_with_replacement, product
from math import comb, isqrt

import sympy as sp


def count(k, d):
    """Number of monomials of weighted degree at most d for (1,2,...,2)."""
    if k < 1:
        raise ValueError("Use at least one generator.")
    if d < 0:
        return 0
    h = d // 2
    return (d + 1) * comb(h + k - 1, k - 1) - 2 * (k - 1) * comb(h + k - 1, k)


def bound(k, n):
    if n < 1:
        raise ValueError("Use a positive algebra length.")
    a, b = 0, n
    while b - a > 1:
        d = (a + b) // 2
        if count(k, d) <= n:
            a = d
        else:
            b = d
    return a


def product_count(n):
    """The dimension lower bound for a list to span by pairwise products."""
    if n < 1:
        raise ValueError("Use a positive algebra length.")
    q = (isqrt(1 + 8 * n) - 1) // 2
    return q + int(q * (q + 1) < 2 * n)


def monomials(k, d):
    """Ordinary homogeneous degree d with the first variable smallest."""
    if k == 1:
        yield (d,)
        return
    for j in range(d + 1):
        yield from ((*w, j) for w in monomials(k - 1, d - j))


def extremal(k, d):
    return tuple(a for i in range(d + 1) for a in monomials(k, i) if 2 * i - a[0] <= d)


def shift(a, i, e):
    return (*a[:i], a[i] + e, *a[i + 1 :])


def monomial_algebra(support):
    """Coordinate multiplication and unit from any nonempty finite lower set."""
    E = {a: j for j, a in enumerate(support)}
    n = len(E)
    k = len(next(iter(E)))
    matrices = [sp.zeros(n) for i in range(k)]
    for a, i in E.items():
        if len(a) != k or min(a) < 0:
            raise ValueError("Invalid exponent list.")
        for j, b in enumerate(a):
            if b:
                h = shift(a, j, -1)
                if h not in E:
                    raise ValueError("A predecessor is missing.")
                matrices[j][i, E[h]] = 1
    return tuple(matrices), sp.eye(n)[:, E[(0,) * k]]


@dataclass
class Chart:
    matrices: tuple
    ranks: tuple
    standard: tuple
    columns: sp.Matrix

    @property
    def degree(self):
        return len(self.ranks) - 1

    def improves(self, old):
        return (
            self.degree <= old.degree
            and self.ranks != old.ranks
            and all(a >= b for a, b in zip(self.ranks, old.ranks))
        )


def chart(matrices, unit):
    """Degree-ordered elimination. A multiple of a rejected monomial is skipped."""
    n = unit.rows
    k = len(matrices)
    V = {}
    ranks = []
    pivots = {}
    for j in range(n):
        for a in monomials(k, j):
            if j == 0:
                value = unit
            else:
                div = [(i, shift(a, i, -1)) for i, h in enumerate(a) if h]
                if any(b not in V for _, b in div):
                    continue
                i, b = div[0]
                value = matrices[i] * V[b]
            col = list(value)
            for p, row in pivots.items():
                c = col[p]
                if c:
                    col = [v - c * z for v, z in zip(col, row, strict=True)]
            p = next((l for l, z in enumerate(col) if z), None)
            if p is not None:
                V[a] = value
                pivots[p] = [z / col[p] for z in col]
            if len(V) == n:
                break
        ranks.append(len(V))
        if len(V) == n:
            return Chart(tuple(matrices), tuple(ranks), tuple(V), sp.Matrix.hstack(*V.values()))
    raise ValueError("Input does not generate the algebra.")


def violation(E):
    """Return indices i,p,q for a nonstandard contraction X_p X_q -> X_i."""
    S = set(E)
    k = len(E[0])
    for a in reversed(E):
        for p, q in combinations_with_replacement(range(k), 2):
            b = shift(shift(a, p, -1), q, -1)
            if min(b) < 0:
                continue
            for i in range(k):
                if shift(b, i, 1) not in S:
                    return i, p, q
    return None


def improve(initial, unit):
    """Yield the initial chart and each strict rank improvement, with its substitution."""
    old = chart(initial, unit)
    k, n = len(initial), unit.rows
    target = bound(k, n)
    yield (), old
    while old.degree > target:
        d = old.degree
        if (d,) + (0,) * (k - 1) not in old.standard:
            A = old.matrices
            for b in product(range(d + 1), repeat=k - 1):
                M = sum((c * v for c, v in zip(b, A[1:], strict=True)), A[0])
                trial = chart((M, *A[1:]), unit)
                if (d,) + (0,) * (k - 1) in trial.standard:
                    old = trial
                    yield ("linear", b), old
                    break
            else:
                raise ArithmeticError("No leading power on the interpolation grid.")
        ijk = violation(old.standard)
        if ijk is None:
            raise ArithmeticError("Check the degree bound.")
        i, p, q = ijk
        A = list(old.matrices)
        square = A[p] * A[q]
        for c in range(1, (d + 2) * n * d + 2):
            A[i] = old.matrices[i] + c * square
            trial = chart(A, unit)
            if trial.improves(old):
                old = trial
                yield ("quadratic", i, p, q, c), old
                break
        else:
            raise ArithmeticError("No improvement in the finite search.")


if __name__ == "__main__":
    # A thin 45-dimensional quotient of the plane local ring.
    M = 14
    matrices, one = monomial_algebra([(i, j) for j in range(3) for i in range((2 - j) * M + 1)])
    print("Uniform degree limit", bound(2, len(one)))
    for change, result in improve(matrices, one):
        print(change, "degree", result.degree, "ranks", result.ranks)
