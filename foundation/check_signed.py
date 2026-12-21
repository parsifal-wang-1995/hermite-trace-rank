"""Exact tests of the signed lattice inverse.

The decoder receives only entropy numbers from minors and bits from a
row-extension oracle. Independently solve the coefficient equations over Q
at every small price and enumerate the sign vectors of the resulting space.
"""

from itertools import combinations, product
from math import inf
from random import Random

import sympy as sp
from flint import fmpq_mat

from signed_lattice import SignedLattice, indispensable, rotation_obstruction, subsets

t = sp.symbols("t")


def valuation(f):
    return min((p[0] for p in sp.Poly(f, t).monoms()), default=inf) if f else inf


def entropy(A):
    out = {frozenset(): 0}
    for S in subsets(range(A.cols)):
        if S:
            out[S] = min(
                (
                    valuation(A.extract(I, sorted(S)).det(method="domain-ge").expand())
                    for I in combinations(range(A.rows), len(S))
                ),
                default=inf,
            )
    return out


def appended(A, J, i, j, delta):
    """The first two added rows give one extra order on i and j.
    A final row with positive ratio may then leave the reading unchanged.
    Test the common leading zeros of all minors by affine interpolation.
    """
    a = delta[J | {i}] - delta[J]
    b = delta[J | {j}] - delta[J]
    C = A[:, sorted(J) + [i, j]]
    first = [0] * len(J)
    C = C.col_join(sp.Matrix([first + [t ** (a + 1), 0], first + [0, t ** (b + 1)]]))
    d = entropy_full(C)
    assert d == delta[J] + a + b + 1
    coefs = []
    for I in combinations(range(C.rows), C.cols - 1):
        B = C[list(I), :]
        c = t**a * B[:, list(range(B.cols - 2)) + [B.cols - 1]].det(method="domain-ge")
        e = t**b * B[:, :-1].det(method="domain-ge")
        coefs.append((sp.expand(c).coeff(t, d - 1), sp.expand(e).coeff(t, d - 1)))
    u, v = next((u, v) for u, v in coefs if v)
    assert u and all(x * v == u * y for x, y in coefs)
    return bool(u * v > 0)


def entropy_full(A):
    return min(
        valuation(A[list(I), :].det(method="domain-ge").expand())
        for I in combinations(range(A.rows), A.cols)
    )


def coefficients(A, max_price):
    """Rows of the finite jet image, sorted by label then by power."""
    return [
        [int(f.coeff(t, h - s)) if h >= s else 0 for f in row for h in range(max_price + 1)]
        for row in A.applyfunc(sp.expand).tolist()
        for s in range(max_price + 1)
    ]


def direct(rows, prices, limit):
    """Kill lower coefficients and project to the requested leading degrees."""
    before = [i * (limit + 1) + j for i, a in enumerate(prices) for j in range(a)]
    at = [i * (limit + 1) + a for i, a in enumerate(prices)]
    cols = before + at
    rref, n = fmpq_mat([[row[i] for i in cols] for row in rows]).rref()
    return [r[-len(at) :] for r in rref.tolist()[:n] if not any(r[: len(before)])]


def minimal_vectors(rows, n):
    """Enumerate the lines left by rank-minus-one independent zero constraints."""
    k = len(rows)
    if not k:
        return set()
    out = set()
    for J in combinations(range(n), k - 1):
        mat, r = fmpq_mat([[row[j] for j in J] + row for row in rows]).rref()
        assert r == k
        z = mat.tolist()[-1]
        if any(z[: k - 1]):
            continue
        s = tuple((int(y > 0) - int(y < 0)) for y in z[-n:])
        out.add(s)
        out.add(tuple(-i for i in s))
    return out


def all_signs(minimal, n):
    """All finite conformal sums of minimal signs."""
    sol = {(0,) * n}
    for row in minimal:
        sol.update(
            {
                tuple(a or b for a, b in zip(x, row))
                for x in sol
                if all(a * b >= 0 for a, b in zip(x, row))
            }
        )
    return sol


def test(A, limit):
    n = A.cols
    U = tuple(range(n))
    d = entropy(A)
    M = SignedLattice(U, d, lambda J, i, j: appended(A, J, i, j, d))
    neg = A.subs(t, -t)
    reversed_model = SignedLattice(U, d, lambda J, i, j: appended(neg, J, i, j, d))
    witness = rotation_obstruction(U, d)
    assert (witness is None) == (M.generators == reversed_model.generators)
    if witness is not None:
        J, i, j = witness
        assert appended(A, J, i, j, d) != appended(neg, J, i, j, d)
    for degree in range(2, 6):
        # Compare the least possible size with direct flat tests on each projection.
        first = rotation_obstruction(U, d, degree)
        size = None
        for S in subsets(U):
            if any(
                len({v % degree for v in g if v != inf}) > 1
                for F, T, g in indispensable(sorted(S), d)
            ):
                size = len(S)
                break
        assert size == (None if first is None else len(first[0]) + 2)
    rows = coefficients(A, limit)
    count = 0
    for a in product(range(limit + 1), repeat=n):
        direct_space = direct(rows, a, limit)
        rank = len(direct_space)
        _, size = min((b - sum(a[i] for i in S), -len(S)) for S, b in d.items())
        assert rank == -size
        minimal = minimal_vectors(direct_space, n)
        expected = all_signs(minimal, n)
        lifted = M.initial_rows(a)
        assert (
            set(lifted) <= expected
            and all_signs(set(lifted) | {tuple(-i for i in row) for row in lifted}, n) == expected
        )
        for sign in product((-1, 1), repeat=n):
            assert M.contains(a, sign) == (sign in expected)
        count += 1
    for j, g in enumerate(M.generators):
        assert M.contains(g.value, g.sign)
        # The support itself is also tested, with exact zeros.
        backup = M.generators
        M.generators = backup[:j] + backup[j + 1 :]
        assert not M.contains(g.value, g.sign)
        M.generators = backup
    return count, len(M.generators), M.queries


def examples():
    yield sp.eye(3), 2
    yield sp.Matrix([[0, 0, 0]]), 1
    yield sp.Matrix([[1, -1, 0, t], [0, t, 0, 1]]), 2
    yield sp.Matrix([[1, 1, 1, 1], [t, 2 * t, 3 * t, 5 * t]]), 3
    yield sp.Matrix([[1, 1, 1, 1], [t, 2 * t, 3 * t, 5 * t], [0, 0, t**2, 0], [0, 0, 0, t**2]]), 3
    yield sp.Matrix([[(t * j) ** i for j in (1, 2, 4, 8)] for i in range(4)]), 3
    rng = Random(1171)
    for r in range(1, 6):
        yield (
            sp.Matrix(
                [
                    [
                        t**i * sum(rng.choice((-1, 0, 0, 1)) * t**j for j in range(3))
                        for _ in range(5)
                    ]
                    for i in range(r)
                ]
            ),
            2,
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    print("rows, columns, price vectors, generators, binary probes")
    total = 0
    for matrix, d in examples():
        counts = test(matrix, d)
        total += counts[0]
        print(matrix.rows, matrix.cols, *counts, flush=True)
    print(total, "initial spaces verified.")
