"""Compare sparse membership probes by direct exact linear algebra on jets.

Each restriction of support <= k fixes a set of coordinates to zero,
allows changes on at most k others, and forgets all remaining labels.
Check every projected contraction in ranks three to six at stationary
orders zero to two. Separately check the second degree example for orders.
"""

from itertools import combinations
from math import prod

import sympy as sp
from flint import fmpq_mat

from check_signed import coefficients, t


def primitive(n, s, z):
    x = sp.Symbol("x")
    if not s:
        return sp.Matrix([[v**j for v in z] for j in range(n)])
    G = sp.Poly(prod((x - w) ** s for w in z), x)
    mat = [[1] * n]
    for j in range(n - 1):
        F = (G * x**j).integrate()
        mat.append([F.eval(w).expand() for w in z])
    return sp.Matrix(mat)


def reductions(M, k, s, cutoff=None):
    n = M.cols
    D = s * n + n - 1 if cutoff is None else cutoff
    rows = coefficients(M, D - 1)
    # Work modulo the entire conductor. Put the coordinates required to
    # vanish first, and project the kernel onto all small remaining subsets.
    S = list(range(n))

    def columns(J):
        return [j * D + h for j in J for h in range(D)]

    def space(rows, C):
        A = fmpq_mat([[r[i] for i in C] for r in rows])
        R, l = A.rref()
        return R.tolist()[:l]

    full = space(rows, columns(S))
    if cutoff is None:
        assert len(full) == n * D - s * n * (n - 1) - n * (n - 1) // 2
    yield full
    for size in range(n):
        for J in combinations(S, size):
            rest = [i for i in S if i not in J]
            rows = space(full, columns((*J, *rest)))
            V = [r[size * D :] for r in rows if not any(r[: size * D])]
            for m in range(1, min(k, n - size) + 1):
                for T in combinations(range(len(rest)), m):
                    yield space(V, columns(T))


def order_family(n, c):
    # The coefficient of t^2 can move in the last polynomial direction.
    u = range(1, n + 1)
    return sp.Matrix(
        [[1] * n, [t * v + c * t**2 * v ** (n - 1) for v in u]]
        + [[t**2 * v**j for v in u] for j in range(2, n - 1)]
        + [[t**3 * v ** (n - 1) for v in u]]
    )


def order_checks(n):
    for support in (n - 2, n - 1):
        a, b = [reductions(order_family(n, c), support, 0, cutoff=3) for c in (0, 1)]
        assert next(a) != next(b)
        differences = sum(x != y for x, y in zip(a, b, strict=True))
        assert bool(differences) == (support == n - 1)


def test(n, k, s):
    u = tuple(2**j for j in range(n))
    M = primitive(n, s, [a * t for a in u])
    V = primitive(n, s, [a * t + a ** (k + 1) * t**k for a in u])
    a, b = reductions(M, k, s), reductions(V, k, s)
    equal = next(a) == next(b)
    if s == 0:
        assert not equal, (n, k)
    count = 0
    for x, y in zip(a, b, strict=True):
        assert x == y, (n, k, s, count)
        count += 1
    return count


if __name__ == "__main__":
    total = 0
    for n in range(3, 7):
        if n >= 4:
            order_checks(n)
        for k in range(1, n - 1):
            total += sum(test(n, k, s) for s in range(3))
    print(total, "projected contractions agree in the monogenic examples.")
