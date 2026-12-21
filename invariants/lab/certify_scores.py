"""Check 5289 simple stationary points in a rational Gaussian covariance model.

Run with Python 3.10 or newer. No external libraries are needed.
Only one of each pair of conjugates is stored. The compressed text gives
42 signed integer numerators per row, alternating real and imaginary parts.
Every denominator is 2**176. No trust in the search, or in floating-point
linear algebra, is needed. Only integer inequalities can certify a box.
See "A direct check of 5289 critical points" for the proof.
"""

from __future__ import annotations

import argparse
import gzip
from itertools import combinations, pairwise
from multiprocessing import Pool
from pathlib import Path

N = 6
M = 21
U = 1 << 176
D = 16 * U
J_SCALE = 16 * D**2
Y_SCALE = 1 << 85
FILE = Path(__file__).resolve().parent / "data" / "covariance_6_17.txt.gz"
PAIRS = [(i, i) for i in range(N)] + list(combinations(range(N), 2))

# Rows are the fifth diagonal entry, followed by the strict upper
# triangle in lexicographic order. Divide the completed matrices by 16.
NORMAL = [
    [-11, 4, 5, 3, 8, 1, 3, 0, 2, 6, -9, 10, 2, -11, 0, -3],
    [-16, 7, 1, -7, -3, -9, 2, 11, -5, -7, -6, -7, -9, 7, -1, 7],
    [-3, -5, 0, 0, -5, 6, 0, 7, -5, 11, 5, -2, 2, 2, 9, 8],
    [-2, -3, 10, -5, 5, -5, -5, -8, 4, -6, -8, -1, 8, 4, -10, 3],
]


def basis():
    W = []
    for k, data in enumerate(NORMAL):
        A = [[0] * N for _ in range(N)]
        A[k][k] = 16
        A[4][4] = data[0]
        A[5][5] = -16 - data[0]
        for (i, j), v in zip(PAIRS[N:], data[1:], strict=True):
            A[i][j] = A[j][i] = v
        W.append(A)
    P = []
    for i, j in PAIRS[4:]:
        A = [[0] * N for _ in range(N)]
        A[i][j] = A[j][i] = 16
        for k in range(4):
            A[k][k] = -(1 + (i != j)) * W[k][i][j]
        P.append(A)
    for A in W:
        for B in P:
            assert sum(A[i][j] * B[i][j] for i in range(N) for j in range(N)) == 0
    for mats, bound in ((P, 13), (W, 2)):
        for i, j in PAIRS:
            assert sum(abs(T[i][j]) for T in mats) <= 16 * bound
    return P, W


P, W = basis()


def mul(A, B):
    cols = list(zip(*B, strict=True))
    return [
        [sum(x * y for x, y in zip(row, col, strict=True)) for col in cols] for row in A
    ]


def add(A, B, sign=1):
    return [
        [x + sign * y for x, y in zip(row, col, strict=True)]
        for row, col in zip(A, B, strict=True)
    ]


def product(A, B):
    """Exact product of Gaussian integer matrices. Use three integer products."""
    ar, ai = A
    br, bi = B
    rr, ii = mul(ar, br), mul(ai, bi)
    cross = mul(add(ar, ai), add(br, bi))
    return add(rr, ii, -1), add(add(cross, ii, -1), rr, -1)


def lift(bases, coords):
    return [
        [sum(x * T[i][j] for T, x in zip(bases, coords, strict=True)) for j in range(N)]
        for i in range(N)
    ]


def jacobian(v):
    T = tuple(lift(P, x[:17]) for x in v)
    W0 = tuple(lift(W, x[17:]) for x in v)
    A = product(T, W0)
    cube = product(A, T)
    for i, j in PAIRS:
        target = D**3 * (i + 2) // 4 if i == j else 0
        res = abs(cube[0][i][j] + T[0][i][j] * D**2 - target) + abs(
            cube[1][i][j] + T[1][i][j] * D**2
        )
        assert res * (1 << 132) < D**3, "residual bound"
    for i in range(N):
        A[0][i][i] += D**2 // 2

    # The first 17 columns are A P_j + P_j A^t, the last four T W_k T.
    columns = [[], []]
    for B in P:
        for out, part in zip(columns, A, strict=True):
            Y = mul(part, B)
            out.append([Y[i][j] + Y[j][i] for i, j in PAIRS])
    for B in W:
        val = product((mul(T[0], B), mul(T[1], B)), T)
        for out, part in zip(columns, val, strict=True):
            out.append([part[i][j] for i, j in PAIRS])
    if not any(v[1]):
        for i in range(N):
            margin = T[0][i][i] - sum(abs(a) for j, a in enumerate(T[0][i]) if i != j)
            assert 4 * margin > D, "strict diagonal dominance at the real center"
    return tuple(list(zip(*a, strict=True)) for a in columns)


def inverse_hint(jac):
    """Guess a dyadic approximate inverse. A bad guess merely fails the test."""
    re, im = jac
    B = [
        [complex(re[i][j] / J_SCALE, im[i][j] / J_SCALE) for j in range(M)]
        + [complex(i == j) for j in range(M)]
        for i in range(M)
    ]
    for i in range(M):
        k = max(range(i, M), key=lambda j: abs(B[j][i]))
        B[i], B[k] = B[k], B[i]
        pivot = B[i][i]
        q = [a / pivot for a in B[i]]
        B[i] = q
        for j in range(M):
            if i != j:
                t = B[j][i]
                B[j] = [v - t * w for v, w in zip(B[j], q, strict=True)]
    return tuple(
        [[round(getattr(v, part) * Y_SCALE) for v in row[M:]] for row in B]
        for part in ("real", "imag")
    )


def max_norm(Y):
    return max(
        sum(abs(x) + abs(y) for x, y in zip(u, v, strict=True))
        for u, v in zip(*Y, strict=True)
    )


def certify(row):
    assert len(row) == 2 * M
    assert max(map(abs, row)) < U * (1 << 20)
    v = (row[::2], row[1::2])
    assert max(abs(x) + abs(y) for x, y in zip(*v, strict=True)) < U * (1 << 20)
    J = jacobian(v)
    Y = inverse_hint(J)
    # From here on the inverse, matrix product and both tests are integer operations.
    assert max_norm(Y) < Y_SCALE * (1 << 35), "inverse bound"
    E = product(Y, J)
    for i in range(M):
        E[0][i][i] -= Y_SCALE * J_SCALE
    assert 2 * max_norm(E) < Y_SCALE * J_SCALE, "approximate left inverse"
    return 1 if not any(v[1]) else 2


def check(workers=1):
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    with gzip.open(FILE, "rt", encoding="ascii") as stream:
        rows = [tuple(map(int, line.split())) for line in stream]
    assert len(rows) == 2645
    # Hermitian conjugates have opposite signs of the first imaginary part.
    assert sum(not any(row[1::2]) for row in rows) == 1
    assert all(row[1] * (1 << 20) > U for row in rows if any(row[1::2]))
    assert all((b[0] - a[0]) * (1 << 24) > U for a, b in pairwise(rows))
    # Inverse at most 2^36, Hessian at most 2^38 and radius 2^-88.
    assert 6 * 36 * 13**2 * 2 * (1 << 21) < 1 << 38
    assert 2 * (1 << 36) * (1 << 38) < 1 << 88
    assert 2 * (1 << 36) * (1 << 88) < 1 << 132
    if workers == 1:
        counts = list(map(certify, rows))
    else:
        with Pool(workers) as pool:
            counts = pool.map(certify, rows, chunksize=12)
    assert sum(counts) == 5289 and counts.count(1) == 1
    print("5289 disjoint Newton boxes, each with a unique simple root.")
    print("One positive-definite real solution and 2644 nonreal conjugate pairs.")
    print("This certificate alone is a lower bound on the generic degree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    check(parser.parse_args().workers)
