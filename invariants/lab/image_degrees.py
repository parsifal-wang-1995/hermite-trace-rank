"""Exact tests of the projection theorem, with no approximate radical sums.

Enumerate all partitions until the first ambiguous degree. In the
twelve-point example the input parameters i,j encode the roots
(exp(2*pi*i/4), exp(2*pi*j/3)). Complex conjugation negates the indices.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm

from sympy import Matrix, eye, zeros


@lru_cache(None)
def core(n: int, v: int):
    """n = k*m^v with k free of nontrivial v-th powers."""
    if n <= 0 or v <= 0:
        raise ValueError("Positive size and denominator required")
    if v == 1:
        return 1, n
    # Repeated divisions avoid a floating nth-root decision.
    m = 1
    d = 2
    while d**v <= n:
        while n % (d**v) == 0:
            n //= d**v
            m *= d
        d += 1
    return n, m


def fingerprint(parts, site):
    u, v = site.numerator, site.denominator
    code = {}
    for n in parts:
        k, m = core(n, v)
        code[k] = code.get(k, 0) + m**u
    return tuple(sorted(code.items()))


def partitions(n, upper=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, upper or n), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p


def test_site(u, v):
    site = Fraction(u, v)
    assert gcd(u, v) == 1 and 0 < u < v
    V, U = 2**v, 2**u
    limit = 2 * (V + U)
    trials = 0
    for n in range(1, limit + 1):
        seen = {}
        for p in partitions(n):
            trials += 1
            code = fingerprint(p, site)
            if code in seen:
                assert n == limit
                if len(seen[code]) != len(p):
                    break
            else:
                seen[code] = p
        else:
            assert n < limit
    a = (V, V) + (2,) * U
    b = (2 * V,) + (1,) * (2 * U)
    assert sum(a) == sum(b) == limit and len(a) != len(b)
    assert fingerprint(a, site) == fingerprint(b, site)
    print(f"site {site}: first collision at N={limit}, {trials} partitions checked")


def multi_collision(sites):
    L = lcm(*(s.denominator for s in sites))
    exponents = {L} | {int(s * L) for s in sites}
    coeffs = [1]
    for i in sorted(exponents):
        coeffs = [a - 2**i * b for a, b in zip([0] + coeffs, coeffs + [0], strict=True)]
    for i in exponents:
        assert sum(b * 2 ** (j * i) for j, b in enumerate(coeffs)) == 0
    assert sum(coeffs) != 0
    return coeffs


def likelihood():
    points = list(product(range(4), range(3)))
    # Characters as exponent rows. Output phases in twelfths of a turn.
    x, y, h = (1, 0), (0, 1), (2, 0)
    checks = [
        ([x], (4, 3, 15, 2, 2)),
        ([y], (3, 4, 16, 1, 1)),
        ([h], (2, 6, 12, 2, 1)),
        ([h, y], (6, 2, 16, 2, 1)),
        ([x, y], (12, 1, 17, 2, 2)),
    ]
    for W, want in checks:

        def phi(t, W=W):
            i, j = t
            return tuple((3 * i * u + 4 * j * v) % 12 for u, v in W)

        all_counts = Counter(map(phi, points))
        real_counts = Counter(
            phi(t) for t in points if 2 * t[0] % 4 == 2 * t[1] % 3 == 0
        )
        outputs = {u for u in all_counts if all(2 * a % 12 == 0 for a in u)}
        D = len(all_counts)
        b = 12 // D
        assert set(all_counts.values()) == {b}
        rr = 12 + sum(all_counts[u] for u in all_counts if u not in outputs) // 2
        assert (D, b, rr, len(outputs), len(real_counts)) == want
        assert 36 - 2 * rr == len(outputs) * b
        # Interpolate the counts of real preimages using moments through N.
        moments = Matrix([sum(real_counts[u] ** s for u in outputs) for s in range(13)])
        mat = Matrix(13, 13, lambda i, j: j**i)
        hist = mat.inv() * moments
        assert sum(hist[1:]) == len(real_counts)
        for s in range(3):
            for t in range(3):
                assert (
                    sum(real_counts[u] ** s * all_counts[u] ** t for u in outputs)
                    == moments[s] * b**t
                )
        print("observations", W, "D,b,real rank,real outputs,reachable", want)
    assert fingerprint((9, 1, 1, 1), Fraction(1, 2)) == fingerprint(
        (4, 4, 4), Fraction(1, 2)
    )


def weighted_forms():
    # Direct Hermite check in R[u,v]/(u²-1,v³-1).
    n = 6

    def multiplication(a, b):
        mat = zeros(n, n)
        for i, j in product(range(2), range(3)):
            mat[3 * ((i + a) % 2) + (j + b) % 3, 3 * i + j] = 1
        return mat

    U, V = multiplication(1, 0), multiplication(0, 1)
    assert U**2 == V**3 == eye(6)
    basis = [multiplication(i, j) for i, j in product(range(2), range(3))]

    def form(m):
        return Matrix([[(m * a * b).trace() for a in basis] for b in basis])

    def signature(m):
        return sum(n if x > 0 else -n if x < 0 else 0 for x, n in m.eigenvals().items())

    h = signature(form(eye(n)))
    h_u = signature(form(U))
    assert (h, h_u) == (2, 0) and (h + h_u) // 2 == 1
    print("real outputs 2, signed u count 0, positive u count 1 via two Hermite forms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    for v in range(2, 5 if args.extended else 4):
        for u in range(1, v):
            if gcd(u, v) == 1:
                test_site(u, v)
    assert multi_collision([Fraction(1, 2), Fraction(1, 3)]) == [-2048, 800, -76, 1]
    multi_collision([Fraction(1, 3), Fraction(2, 3), Fraction(3, 4), Fraction(1, 5)])
    likelihood()
    weighted_forms()


if __name__ == "__main__":
    main()
