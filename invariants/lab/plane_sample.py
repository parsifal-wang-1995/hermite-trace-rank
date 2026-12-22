"""Two positive rational samples in one fixed 9 by 9 linear covariance model.

On each sample the residual central germ is a real A27 with a positive
transverse square. The two possible signs of the 28th power both occur.
We solve in a quotient of length 45 and independently verify the
determinant equation there by direct expansion with a dual number.
"""

import json
from argparse import ArgumentParser
from functools import cache
from math import comb
from pathlib import Path

from flint import fmpq, fmpq_mat, fmpq_poly, fmpz_mat
from symmetric_jets import plane

N = 9
R = 20
VALUES = [(i, j) for j in range(3) for i in range(29 - 14 * j)]
DEGREES = [(i, h - i) for h in range(N) for i in range(h + 1)]
LOOKUP = {v: j for j, v in enumerate(VALUES)}
SLOTS = [(i, j) for i in range(N) for j in range(i, N)]
I = fmpz_mat(N, N, [int(i == j) for i in range(N) for j in range(N)])
ZERO = fmpq_poly([])
X = fmpq_poly([0, 1])
ONE = fmpq_poly([1])
UNIT = (ONE, ZERO, ZERO)
O = (ZERO, ZERO, ZERO)


def substitution(degree):
    """Contributions from x^a (y+x^2+x^7)^(degree-a)."""
    for a in range(degree + 1):
        b = degree - a
        for j in range(min(b + 1, 3)):
            for u in range(b - j + 1):
                term = (a + 2 * (b - j) + 5 * u, j)
                if term in LOOKUP:
                    yield a, LOOKUP[term], comb(b, j) * comb(b - j, u)


def shapes():
    model = plane(8)
    return tuple(fmpz_mat(N, N, [int(t) for t in x]) for x in model.shapes)


def coefficients(A, B):
    # Homogeneous rows of the inverse and the normalized inverse determinant.
    powers = []
    old = [I]
    for d in range(29):
        powers.append(old)
        new = [fmpz_mat(N, N) for _ in range(d + 2)]
        for i, M in enumerate(old):
            new[i] -= B * M
            new[i + 1] -= A * M
        old = new
    base = [[1]]
    for d in range(1, 29):
        row = [0] * (d + 1)
        for j in range(1, d + 1):
            for i, M in enumerate(powers[j]):
                t = sum(M[l, l] for l in range(N))
                if t:
                    for h, b in enumerate(base[d - j]):
                        row[h + i] += t * b
        base.append([v * fmpq(1, N * d) for v in row])
    return powers, base


def solve(A, B):
    e = fmpq(1, 2**R)
    powers, base = coefficients(A, B)
    rows = [[0] * len(SLOTS) for _ in VALUES]
    chart = fmpz_mat(len(VALUES), len(DEGREES))
    target = [0] * len(VALUES)
    for d in range(29):
        for a, i, u in substitution(d):
            if d < N:
                chart[i, DEGREES.index((a, d - a))] += u
            t = u * e**d
            target[i] += t * base[d][a]
            M = powers[d][a]
            for j, (v, w) in enumerate(SLOTS):
                if M[v, w]:
                    rows[i][j] += t * (1 + (v != w)) * M[v, w]
    assert chart.det() == -224
    target[LOOKUP[(0, 2)]] += e**9
    V = fmpq_mat(rows)
    for sign in (1, -1):
        rhs = target.copy()
        rhs[LOOKUP[(28, 0)]] += sign * e**9
        rhs = fmpq_mat(len(VALUES), 1, rhs)
        values = V.solve(rhs)
        assert V * values == rhs
        W = fmpq_mat(N, N)
        for (i, j), z in zip(SLOTS, values.entries(), strict=True):
            W[i, j] = W[j, i] = z
        assert sum(W[i, i] for i in range(N)) == 1
        margin = min(W[i, i] - sum(abs(W[i, j]) for j in range(N) if i != j) for i in range(N))
        assert margin > fmpq(1, 100)
        verify(A, B, W, sign)
        yield sign, W, margin


def add(a, b):
    return tuple(u + v for u, v in zip(a, b, strict=True))


def scale(a, c):
    return tuple(c * v for v in a)


def multiply(a, b):
    return tuple(
        sum((a[i] * b[k - i] for i in range(k + 1)), ZERO).truncate(29 - 14 * k) for k in range(3)
    )


def power(a, n):
    out = UNIT
    for _ in range(n):
        out = multiply(out, a)
    return out


def verify(A, B, W, sign):
    """Check det(M + u*W) to first order in u, by Laplace expansion."""
    e = fmpq(1, 2**R)
    matrix = [
        [
            (
                int(i == j) * ONE + e * (A[i, j] * X + B[i, j] * (X**2 + X**7)),
                e * B[i, j] * ONE,
                ZERO,
            )
            for j in range(N)
        ]
        for i in range(N)
    ]

    @cache
    def minor(cols):
        if not cols:
            return UNIT, O
        i = N - len(cols)
        f, h = O, O
        for k, j in enumerate(cols):
            M = matrix[i][j]
            if M == O and not W[i, j]:
                continue
            d, p = minor(cols[:k] + cols[k + 1 :])
            parity = (-1) ** k
            f = add(f, scale(multiply(M, d), parity))
            h = add(h, scale(add(multiply(M, p), scale(d, W[i, j])), parity))
        return f, h

    D, H = minor(tuple(range(N)))
    assert D[0][0] == H[0][0] == 1
    rhs = add(UNIT, scale((sign * X**28, ZERO, ONE), N * e**9))
    assert power(H, N) == multiply(power(D, N - 1), rhs)
    minor.cache_clear()


def run(path=None):
    if not __debug__:
        raise SystemExit("Run the certificate with assertions.")
    A, B = shapes()

    def encode(M):
        return [list(map(str, row)) for row in M.tolist()]

    data = {"A": encode(A), "B": encode(B), "epsilon": "1/1048576", "samples": []}
    for sign, W, margin in solve(A, B):
        print(
            "Sign",
            sign,
            "normalized margin greater than 1/100, determinant and 45 moment equations verified.",
        )
        data["samples"].append(
            {"sign": sign, "sample": encode(N * W), "normalized_margin": str(margin)}
        )
    if path:
        Path(path).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path)
    run(parser.parse_args().json)
