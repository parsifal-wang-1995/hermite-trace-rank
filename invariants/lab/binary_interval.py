"""Construct consecutive determinants with binary entries.

The k-channel recurrence comes from a Walsh transform and a Hadamard
matrix. All rounding, matrix assembly and checks use exact arithmetic.
In particular a requested integer is verified by taking a determinant of
the actual output. Run without options for the small examples.
"""

from __future__ import annotations

import argparse
from itertools import pairwise
from math import isqrt, prod
from pathlib import Path

from sympy import Matrix, eye, isprime, zeros


def hadamard(k):
    """Supply small Hadamard matrices with diagonal +1 for the examples."""
    if k < 16:
        raise ValueError("use an order at least 16")
    if k & (k - 1) == 0:
        h = Matrix(
            [
                [1 - 2 * ((i & (j ^ i)).bit_count() % 2) for j in range(k)]
                for i in range(k)
            ]
        )
    elif k % 4 == 0 and isprime(k - 1):
        p = k - 1
        h = eye(k)
        for i in range(p):
            h[p, i], h[i, p] = 1, -1
            for j in range(p):
                if i != j:
                    h[i, j] = 1 if pow(i - j, p // 2, p) == 1 else -1
    else:
        raise ValueError("demo accepts powers of two and Paley orders with prime k-1")
    assert h * h.T == k * eye(k)
    return h


def order(m):
    """Order each weight layer by a reflected Gray code, relabel at joins."""
    n = 1 << m
    gray = [i ^ (i >> 1) for i in range(n)]
    out = [0]
    for w in range(1, m + 1):
        layer = [a for a in gray if a.bit_count() == w]
        start, end = layer[0], out[-1]
        new = end | ((end + 1) & ~end)
        u = sorted(range(m), key=lambda i: (start >> i) & 1)
        v = sorted(range(m), key=lambda i: (new >> i) & 1)
        out.extend(sum(((a >> i) & 1) << j for i, j in zip(u, v)) for a in layer)
    assert sorted(out) == list(range(n))
    assert all(1 <= (x ^ y).bit_count() <= 2 for x, y in pairwise(out))
    return out


def bits(x):
    return [1 << j for j in range(x.bit_length()) if x >> j & 1]


def row_data(m):
    """Return (character, previous character, t, subgroup tests, earlier rows)."""
    seq = order(m)
    indices = {a: i for i, a in enumerate(seq)}
    for i in range(1, len(seq)):
        a, b = seq[i], seq[i - 1]
        basis = bits(a & b) + [a ^ b]
        t = 1 << (a.bit_count() - 1)
        family = [b]
        for x in basis:
            family += [y ^ x for y in family]
        rows = sorted(indices[x] for x in family)
        assert len(set(rows)) == len(rows) == 2 * t
        assert rows[-2:] == [i - 1, i]
        yield a, b, t, basis, rows[:-1]


def parity(a, z):
    return (a & z).bit_count() % 2


def binary_system(m, h, data):
    k, n = h.rows, 1 << m
    rows = [[int(s == u) for _ in range(n) for u in range(k)] for s in range(k)]
    hs = [[int(v) for v in row] for row in h.tolist()]
    for _, b, _, basis, _ in data:
        flip = [not any(parity(x, z) for x in basis) for z in range(n)]
        for s in range(k):
            rows.append(
                [
                    (1 - hs[s][u]) // 2 ^ parity(b, z) ^ int(s == u and flip[z])
                    for z in range(n)
                    for u in range(k)
                ]
            )
    return Matrix(rows)


def recurrence(h, data):
    k = h.rows
    system = [zeros(k), eye(k)]
    for _, _, t, _, earlier in data[1:]:
        x = t * h * system[-1] - sum((system[j] for j in earlier), zeros(k))
        system.append(x)
    return system


def response(m, data, x):
    """Solve B Y = W independently of any rounding using inverse Walsh."""
    n, k = 1 << m, x[1].rows
    blocks = []
    for z in range(n):
        b = sum(
            ((2 * parity(a, z) - 1) * x[i] for i, (a, *_) in enumerate(data, 1)),
            zeros(k),
        )
        # D y = -X, so sum chi * y = 2 X.
        v = -2 * b / n
        assert all(e.is_Integer for e in v)
        blocks.append(v)
    return Matrix.vstack(*blocks)


def capacity(m, k):
    """A conservative integral bound. The proof uses sqrt(k), without floors."""
    r = prod(isqrt(k * t * t) - 2 for _, _, t, _, _ in list(row_data(m))[1:])
    return r // (isqrt(k - 1) + 1)


def companion(base, k, integer):
    if base < 2 or not 0 <= integer < base**k:
        raise ValueError("requested value is outside this interval")
    z = zeros(k)
    for i in range(k - 1):
        z[i, i] = base
        z[i, i + 1] = -1
    for i in range(k):
        integer, digit = divmod(integer, base)
        z[k - 1, i] = digit
    return z


def encode_rows(z, x, data):
    """Round at successive scales and convert to coefficients in y."""
    k, n = z.rows, len(x)
    residual = z
    c = zeros(k, n * k)
    for i in range(n - 1, 0, -1):
        inv, d = x[i].to_DM().inv_den()
        numerator = residual * inv.to_Matrix()
        d = int(d)
        a = numerator.applyfunc(lambda v, d=d: (2 * int(v) + d) // (2 * d))
        assert max(map(abs, a)) <= k * n + 1
        residual = residual - a * x[i]
        for j in range(n):
            if parity(data[i - 1][0], j):
                c[:, j * k : (j + 1) * k] -= a
    assert residual == zeros(k)
    return c


def digits(length):
    """Upper triangular T with e_0 T^{-1} = (1,-1,-1,2,-2,-2,4,...)."""
    size = 3 * length
    t = eye(size)
    for j in range(0, size, 3):
        t[j, j + 1] = t[j, j + 2] = 1
        if j + 3 < size:
            t[j + 1, j + 3] = t[j + 2, j + 3] = 1
    w = Matrix([[a << i for i in range(length) for a in (1, -1, -1)]])
    assert w * t == eye(size)[:1, :]
    return t, w


def replace(b, c):
    """Replace k response rows with -C using binary rows and unit pivots."""
    k = c.rows
    length = max(1, int(max(map(abs, c))).bit_length())
    t, w = digits(length)
    d = t.rows
    extra = d * k
    answer = zeros(b.rows + extra)
    answer[extra:, extra:] = b
    for i in range(k):
        e, row = d * i, extra + k + i
        answer[e : e + d, e : e + d] = t
        answer[row, extra:] = zeros(1, b.rows)
        answer[row, e] = 1
        for j, v in enumerate(c.row(i)):
            for power in range(length):
                if (abs(int(v)) >> power) & 1:
                    answer[e + 3 * power + int(int(v) < 0), extra + j] = 1
        assert w * answer[e : e + d, extra:] == c.row(i)
    return answer


def construct(m, k, integer, *, check_blocks=True):
    """Build a square 0-1 matrix and check its determinant directly."""
    h = hadamard(k)
    data = list(row_data(m))
    z = companion(capacity(m, k), k, integer)
    assert z.to_DM().det() == integer
    b = binary_system(m, h, data)
    x = recurrence(h, data)
    c = encode_rows(z, x, data)
    if check_blocks:
        assert abs(b.to_DM().det()) == 1
        y = response(m, data, x)
        assert b * y == eye(b.rows)[:, k : 2 * k]
        assert c * y == z
    out = replace(b, c)
    assert all(v in (0, 1) for v in out)
    value = int(out.to_DM().det())
    assert abs(value) == integer
    if value < 0:
        out.row_swap(0, 1)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    parser.add_argument("--target", type=int)
    parser.add_argument("--order", type=int, default=16)
    parser.add_argument("--bits", type=int, default=2)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.target is None and args.output:
        parser.error("specify --target with --output")
    if args.target is not None:
        trials = [(args.bits, args.order, args.target)]
    else:
        for m in range(1, 10):
            data = list(row_data(m))
            assert prod(d[2] for d in data) == 1 << (m * 2 ** (m - 1) - 2**m + 1)
        trials = [(2, 16, 20261221), (2, 20, 41)]
        if args.extended:
            trials.extend(
                [
                    (2, 16, 0),
                    (2, 16, 1),
                    (2, 16, capacity(2, 16) ** 16 - 1),
                    (3, 16, 10**50 + 31),
                    (3, 20, capacity(3, 20) ** 20 - 1),
                ]
            )
    for m, k, u in trials:
        out = construct(m, k, u)
        print(f"N={1 << m}, k={k}, radix={capacity(m, k)}, order={out.rows}, det={u}")
        if args.output:
            args.output.write_text(
                "\n".join("".join(map(str, row)) for row in out.tolist()) + "\n"
            )


if __name__ == "__main__":
    main()
