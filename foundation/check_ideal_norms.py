"""Independent finite checks for the comparison between acting modules.

The binary test examines every full support subspace including ones
not closed under multiplication. In the four-sheet example the test
verifies feasibility and the optimality conditions using rational
arithmetic. It checks the powers of the optimizing variables to avoid
approximating roots.
"""

from fractions import Fraction as Q
from itertools import product

from check_weighted_hall import basis, subspaces


def covers(S, n):
    return all(any(v >> i & 1 for v in S) for i in range(n))


def criterion(S, n):
    """Small codimension or rank at most one off the coordinate lines."""
    if len(S) >= n - 1:
        return True
    keep = sum(1 << i for i in range(n) if len(basis((*S, 1 << i))) > len(S))
    return len(basis(v & keep for v in S)) <= 1


def product_space(S, U):
    return basis(v & w for v in S for w in U)


def check_orders(n):
    candidates = [s for s in subspaces(n) if covers(s, n)]
    ok = 0
    orders = 0
    units = (1 << n) - 1
    for S in candidates:
        failure = any(len(product_space(S, U)) > len(S) + len(U) - 1 for U in candidates)
        assert failure != criterion(S, n)
        ok += not failure
        # Necessity can be witnessed by 1 and a sum of two coordinate vectors.
        rank_two = any(
            len(product_space(S, (units, (1 << i) | (1 << j)))) > len(S) + 1
            for i in range(n)
            for j in range(i)
        )
        assert failure == rank_two
        if basis((*S, units)) == S and product_space(S, S) == S:
            orders += 1
            block_types = [tuple((v >> i) & 1 for v in S) for i in range(n)]
            nontrivial = sum(block_types.count(t) > 1 for t in set(block_types))
            assert failure == (nontrivial >= 2)
    return len(candidates), ok, orders


A = (0, 1, 2, 2)
B = (0, 1, 1, 1)
C = (0, 1, 0, 1)


def inclusion_test():
    for D in A, B, C:
        for i, j in product(range(4), repeat=2):
            assert D[i ^ j] <= D[i] + D[j]
    assert all(A[i] >= B[i] >= C[i] for i in range(4))
    # Character exponents of I with reduction spanned by 1 and x.
    I = (0, 0, 1, 1)
    IC = tuple(min(I[g] + C[g ^ j] for g in range(4)) for j in range(4))
    assert IC == (0, 0, 0, 0)
    assert sum(IC) - sum(C) < sum(I) - sum(B)


def optimality(q):
    """X_i^(1/b) is constant within each group. Test KKT after fixing X_0=1."""
    for D, group in ((B, (0, 1, 0, 0)), (C, (0, 1, 0, 1))):
        y = tuple(q ** (u - v) for u, v in zip(A, D))
        means = tuple(sum(t for g, t in zip(group, y) if g == k) / group.count(k) for k in (0, 1))
        X = tuple(means[g] / means[0] for g in group)
        assert all(Q(1) <= r <= 1 / q for r in X)
        # Checking exponent b=1 is enough by convexity of the order inequalities.
        for i, j in product(range(4), repeat=2):
            assert X[i ^ j] >= X[i] * q ** (D[i] + D[j] - D[i ^ j])
        # The sign of the derivative in log X_i depends only on the group
        # mean minus y_i. X_y and X_xy in B are constrained by X_i >= 1.
        residual = [means[g] - t for g, t in zip(group, y)]
        assert all(sum(r for i, r in zip(group, residual) if i == g) == 0 for g in (0, 1))
        if D == B:
            assert residual[1] == 0 and min(residual[2:]) >= 0
        else:
            assert all(group[i] == group[i ^ 2] for i in range(4))


def midpoint_crossing():
    def poly(x):
        return x**7 - 15 * x**6 + 49 * x**5 + 29 * x**4 + 79 * x**3 + 47 * x**2 + 3 * x - 1

    for x in range(9):
        # Identity of polynomials of degree at most eight by interpolation.
        lhs = 4 * (1 + x) * (1 + x * x) - 3 * (1 + 2 * x) - x * x * (2 - x) ** 2
        assert lhs**2 - 12 * (1 + 2 * x) * x * x * (2 - x) ** 2 == (x - 1) * poly(x)
    a = Q(1094584295, 10**10)
    b = a + Q(1, 10**10)
    assert poly(a) < 0 < poly(b)
    return a, b


if __name__ == "__main__":
    cases = [check_orders(n) for n in range(1, 6)]
    print("Full support, passing spaces and overorders in ranks 1 to 5", cases)
    inclusion_test()
    for i in range(1, 201):
        optimality(Q(i, 201))
    print(
        "200 rational checks for both orders and the exact midpoint interval", midpoint_crossing()
    )
