"""Cutoffs, signs and exact scaled D_n inverses in the simple-type summary.

Write z_i=c w_i, r=c^2 h and T=c*t^(N-1). After division by c^2
in the first group of equations the entire system is rational in T.
"""

from itertools import combinations, pairwise
from math import prod

from d_inverse import indices, signs
from flint import ctx, fmpq, fmpq_mat, fmpq_series


def polynomial(factors, constant):
    out = [fmpq_series([constant])]
    for a, b in factors:  # a X+b
        out = [u * a + v * b for u, v in zip([0, *out], [*out, 0])]
    return out


def value(poly, x):
    return sum(z * x ** (j - 1) / (j - 1) for j, z in enumerate(poly) if j >= 2) - poly[0] / x


def target(N, M=2):
    G = [M ** (2 * i) for i in range(1, N + 1)]
    G[-1] *= 3
    V = prod(G)
    x = [-2, -1, fmpq(2, 3)]
    w = [fmpq_series([i]) for i in G]
    C = (-1) ** (N + 1)
    H = polynomial([(1, 0)] * 3 + [(1, -a) for a in w], C)
    outer = [value(H, a)[0] for a in w]
    inner = [i * V for i in (fmpq(10, 3), fmpq(19, 6), fmpq(-34, 9))]
    assert all(outer) and len(set(outer)) == N and len(set(inner)) == 3
    assert V * prod(x) == (2 * M ** (N * (N + 1) // 2)) ** 2
    start = [fmpq_series([i]) for i in x] + w + [fmpq_series([0])]
    return start, inner + outer


def residual(T, p, h):
    w, v, r = p[:3], p[3:-1], p[-1]
    N = len(v)
    C = (-1) ** (N + 1)
    L = polynomial([(1, -z) for z in w] + [(T, -z) for z in v], C)
    M = polynomial([(1, -T * z) for z in w] + [(1, -z) for z in v], C)
    constraint = sum(1 / z for z in w) + T * sum(1 / z for z in v)
    vals = [r + value(L, z) for z in w] + [T * T * r + value(M, z) for z in v]
    return [constraint] + [x - y for x, y in zip(vals, h)]


def lift(N, length):
    ctx.cap = length
    T = fmpq_series([0, 1])
    p, h = target(N)
    assert not any(z[0] for z in residual(T, p, h))
    columns = []
    for i in range(len(p)):
        trial = p[:]
        trial[i] += T
        columns.append([z[1] for z in residual(0, trial, h)])
    inverse = fmpq_mat(columns).transpose().inv()
    for j in range(1, length):
        delta = inverse * fmpq_mat(len(p), 1, [z[j] for z in residual(T, p, h)])
        p = [x - T**j * y for x, y in zip(p, delta.entries())]
    assert not any(residual(T, p, h))
    neg = [x(-T) for x in p]
    assert not any(residual(-T, neg, h))
    return p, h


def check_words(N, h):
    n = N + 3
    # Heights as leading pairs of coefficients at orders N+2 and 3N.
    heights = [(0, k) for k in h[:3]] + [(k, 0) for k in h[3:]]
    for cut, order in ((2, range(n)), (N + 2, [*range(n - 1, 2, -1), 0, 1, 2])):
        assert tuple(1 if heights[j] > heights[i] else -1 for i, j in pairwise(order)) == signs(
            n, cut
        )
        assert indices(n, cut).count(0) == ((N + 1) // 2 if cut == 2 else 0)
    assert ((-1) ** (n - 2) == (-1) ** (n - N - 2)) == (n % 2 == 1)


def check_projections(N, p):
    # Both specializations c=1,-1 have unit leading coefficients. Verify
    # the minimum minor on each triple directly. The leading Y coefficient
    # is common on the inner block. The common factor in b can be dropped.
    w = [z[0] for z in p[:3]]
    v = [z[0] for z in p[3:-1]]
    for c in [1, -1]:
        X = [c * z for z in w] + v
        Y = [1 / (c * x) for x in X]
        for S in combinations(range(N + 3), 3):
            k = sum(i < 3 for i in S)
            if k <= 1:
                A = [[1, X[i] if i >= 3 else 0, X[i] ** 2 if i >= 3 else 0] for i in S]
            elif k == 2:
                A = [[1, X[i] if i >= 3 else 0, Y[i] if i < 3 else 0] for i in S]
            else:
                A = [[1, X[i], Y[i]] for i in S]
            assert fmpq_mat(A).det()


def check_univariate(n):
    for eps in (1, -1):
        orders = []
        for first in ((2, 1, 4, 3), (3, 1, 4, 2)):
            ranks = list(first) + [(-1 if i % 2 else 1) * (i + 1) for i in range(4, n)]
            want = [eps * (-1) ** (n - i) for i in range(1, n)]
            if want[0] > 0:
                ranks = [-r for r in ranks]
            assert [1 if b > a else -1 for a, b in pairwise(ranks)] == want
            orders.append({x: (i % 2) for i, x in enumerate(ranks)})
        assert orders[0].keys() == orders[1].keys() and orders[0] != orders[1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    for N in range(2, 11):
        p, h = lift(N, 6)
        check_words(N, h)
        check_projections(N, p)
    for n in range(4, 101):
        check_univariate(n)
    print("D5 through D13 lifted modulo T^6, both orientations and every triple.")
    print("Alternating comparisons checked through A100 for both signs.")
