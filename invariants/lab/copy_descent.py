"""Adaptive integer repetitions at one discount, with a bounded-copy oracle.

Unknown: the filtration of a reduced complex curve with given indices.
Given: the indices, an upper bound on the defect and an oracle for Z(c).
Only the oracle evaluates a curve. All requested counts are positive integers.
The inversion uses rational interval estimates and integer relation recovery.
"""

from fractions import Fraction as F
from math import ceil, isqrt, lcm

from sympy import integer_nthroot


def root_lower(z, e, d):
    """Lower multiple of 1/d for the positive e-th root of z."""
    z = F(z)
    return F(int(integer_nthroot(z.numerator * d**e // z.denominator, e)[0]), d)


def relation_scale(K, D, e):
    H = K**D
    r = e + 1
    R = 2 ** (r + 1) * r * H
    return 1 << ((r + 1) * R * H * (2 * e * K * H * R) ** (e - 1)).bit_length()


def integer_relation(w):
    """Plain LLL on the rows [I | w] with exact nearest-integer rounding.

    Intended for small algebraic degrees. Recompute the orthogonalization
    after a swap, and update its coefficients after integer row additions.
    The caller checks both the height bound and lattice membership.
    """
    r = len(w)
    b = [[int(i == j) for j in range(r)] + [x] for i, x in enumerate(w)]

    def dot(u, v):
        return sum(x * y for x, y in zip(u, v))

    def orthogonalize():
        g, norm, mu = [], [], []
        for a in b:
            cs = [dot(a, y) / v for y, v in zip(g, norm)]
            z = [F(x) - sum(c * y[j] for c, y in zip(cs, g)) for j, x in enumerate(a)]
            g.append(z)
            norm.append(dot(z, z))
            mu.append(cs)
        return mu, norm

    mu, norm = orthogonalize()
    k = 1
    while k < r:
        for j in reversed(range(k)):
            t = round(mu[k][j])
            if t:
                b[k] = [x - t * y for x, y in zip(b[k], b[j])]
                mu[k][j] -= t
                for i in range(j):
                    mu[k][i] -= t * mu[j][i]
        if norm[k] >= (F(3, 4) - mu[k][k - 1] ** 2) * norm[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            k = max(k - 1, 1)
            mu, norm = orthogonalize()
    return b[0]


def recover_digits(K, D, e, mass, T):
    """Given the rounded value T*a, recover all integer orders on one branch."""
    q = F(K - 1, K)
    # The lattice consists of an integer relation candidate and its scaled residual.
    w = [int(T * root_lower(q**i, e, T)) for i in range(e)] + [mass]
    r = e + 1
    row = integer_relation(w)
    R = 2 ** (r + 1) * r * K**D
    assert sum(z * z for z in row) <= R * R
    assert sum(x * y for x, y in zip(row, w)) == row[-1]
    assert row[e]
    p = [F(-row[j], row[e]) for j in range(e)]
    powers = {q**j: j for j in range(D + 1)}
    d = tuple(powers[x] for x in p)
    est = sum(v * y for v, y in zip(p, w))
    assert abs(est - mass) <= r
    return d


def decode(e, D, ell, oracle, *, conservative=False):
    """Return H(ell), the positive-order parts of every pivot, and diagnostics.

    The convention is |oracle(c,prec)-Z(c)| <= 1/prec at discount
    q_t=(K-1)/K for K=8*(D+1)+3. The answer is an ordinary Fraction.
    """
    e, ell = tuple(e), tuple(ell)
    r = len(e)
    n = sum(e)
    assert len(ell) == r and min(e) > 0 and D >= 0
    g = [min(d * D, max(0, j)) for d, j in zip(e, ell)]
    K = 8 * (D + 1) + 3
    q = F(K - 1, K)
    R = K * r * max(lcm(i, j) for i in e for j in e)
    chamber = 1 + F(1, 3 * R)
    lam = [
        root_lower(1 / q**j, d, 1024 * R) * (1 + F(i + 1, 2 * R))
        for i, (j, d) in enumerate(zip(g, e))
    ]
    assert all(1 <= v <= 2 for v in lam)
    calls = 0
    max_c = 0
    max_bits = 0

    def read(c, prec):
        nonlocal calls, max_c, max_bits
        assert all(isinstance(x, int) and 0 < x <= 4 * m + 1 for x in c)
        max_c = max(max_c, *c)
        calls += 1
        max_bits = max(max_bits, prec.bit_length())
        return oracle(tuple(c), prec)

    def diffs(prec):
        base = read(c, prec)
        for i in range(r):
            u = c.copy()
            u[i] += 1
            yield read(u, prec) - base

    steps = 0
    for factor in [128] if conservative else [4, 16, 128]:
        root = isqrt(factor * R) + 1
        m = root**2
        c = [ceil(m * v * v) for v in lam]
        done = False
        for _ in range(4 * m * r + 1):
            measured = [
                2 * root * v * z / d for v, z, d in zip(lam, diffs(512 * m * root), e)
            ]
            j = min(range(r), key=measured.__getitem__)
            if factor == 128:
                if measured[j] >= 1 - F(8, m):
                    done = True
                    break
                nxt = ceil(c[j] * (measured[j] + F(2, m)) ** 2)
            else:
                # Inexpensive first attempts. Certify the stopping condition
                # or a safe descent step by the actual secant intervals.
                low = measured[j] - F(1, 64 * m)
                upper = [
                    min(1, (z + F(1, 64 * m)) * (1 + F(1, 2 * k)))
                    for k, z in zip(c, measured)
                ]
                if max(upper) * (1 + F(1, 2 * min(c))) < low * chamber:
                    done = True
                    break
                nxt = ceil(c[j] * upper[j] ** 2)
                if upper[j] >= low * chamber or nxt >= c[j]:
                    break
            assert m <= 2 * nxt and nxt < c[j]
            c[j] = nxt
            steps += 1
        if done:
            break
    else:
        raise ArithmeticError("descent did not terminate")
    # At this terminal price all forward differences are within a single chamber.
    scales = [relation_scale(K, D, d) for d in e]
    prec = 65536 * m * n * n * max(scales)
    result = []
    for d, k, rho, T in zip(e, c, diffs(prec), scales):
        scale = root_lower(k + 1, 2, prec) + root_lower(k, 2, prec)
        mass = round(T * (rho * scale) ** 2 / d)
        result.append(recover_digits(K, D, d, mass, T))
    h = sum(
        max(0, (j - i + d - 1) // d - t)
        for j, d, row in zip(ell, e, result)
        for i, t in enumerate(row)
    )
    assert sum(map(sum, result)) <= D
    return h, tuple(result), (steps, calls, max_c, max_bits)


class DiagonalUnion:
    """An independent oracle for O·1 plus the direct sum of t^b on each branch.

    The priced mass on the nonconstant modes is linear. On the constant
    modes it is q_t^b sum y_i + (1-q_t^b) max y_i. Solve this explicitly by
    sorting the ratios of the charges to the linear coefficients.
    """

    def __init__(self, e, b, D):
        self.e = tuple(e)
        self.b = b
        self.n = sum(self.e)
        self.q = F(1) - F(1, 8 * (D + 1) + 3)
        self.cache = {}
        assert self.n * b - b <= D

    def __call__(self, c, prec):
        # Rounding coefficients down by <=e_i/p loses at most 2/p
        # relatively in the price, including when the active set changes.
        p = 64 * self.n * max(c) * prec
        p = 1 << p.bit_length()
        if p not in self.cache:
            self.cache[p] = [
                self.q**self.b * sum(root_lower(self.q**j, d, p) for j in range(d))
                for d in self.e
            ]
        t = self.cache[p]
        h = 1 - self.q**self.b
        w = [i * j for i, j in zip(self.e, c)]
        ordered = sorted(range(len(c)), key=lambda i: w[i] / t[i], reverse=True)
        S = 0
        T = h
        for k, i in enumerate(ordered):
            if w[i] * T < S * t[i]:
                break
            S += w[i]
            T += t[i]
        else:
            k = len(c)
        v = root_lower(S * T, 2, p)
        return v + sum(root_lower(w[i] * t[i], 2, p) for i in ordered[k:])

    def hilbert(self, ell):
        diag = max(min(self.b, (max(0, j) + d - 1) // d) for d, j in zip(self.e, ell))
        return diag + sum(max(0, j - self.b * d) for d, j in zip(self.e, ell))


def main():
    for e, b in [
        ((1, 1, 1), 2),
        ((2, 3), 1),
        ((1, 2, 3), 2),
        ((1,) * 12, 1),
        ((2, 3, 5), 1),
    ]:
        D = (sum(e) - 1) * b
        model = DiagonalUnion(e, b, D)
        stats = []
        for ell in [
            tuple(0 for _ in e),
            tuple(d * b - i % 3 for i, d in enumerate(e)),
            tuple(d * D + 1 - 2 * i for i, d in enumerate(e)),
        ]:
            h, digits, out = decode(e, D, ell, model)
            assert h == model.hilbert(ell) and sum(map(sum, digits)) == D
            stats.append(out)
        print(
            f"e={e}, defect={D}, 3 exact recoveries. Max steps, calls, copies, bits",
            tuple(map(max, zip(*stats))),
        )


if __name__ == "__main__":
    main()
