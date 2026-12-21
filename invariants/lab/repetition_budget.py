"""Decode two labelled branches using rational scales and at most two copies.

The oracle receives a rational discount in the integer normalization and
a pair of counts. It returns **only** the squared reading. The decoder
sees no prices, minors, series coefficients or active pivot information.
The final tests build the three-branch obstruction in coefficient rows.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, lcm

from branch_filtrations import hilbert
from branch_prices import TwoBranches, matched_levels
from placed import Radical, rational_sqrt
from sympy import Matrix, integer_nthroot


def valuation_two(x):
    def v(n):
        return (n & -n).bit_length() - 1

    if not x:
        raise ValueError("expected nonzero input")
    return v(x.numerator) - v(x.denominator)


def grid(e, bound):
    """Round the targets 2^(-B/j) down to odd fractions congruent to 1 mod h."""
    h = 1 << max(e).bit_length()
    B = 2 * (2 * max(e)).bit_length()
    J = B * (3 * bound + 1)
    v = (16 * h * J * J << B) + 1
    for j in range(1, J + 1):
        u = int(integer_nthroot(v**j >> B, j)[0])
        u -= (u - v) % h
        yield F(u, v)


def digits(x, q, bound):
    """Read the exponents of a binary polynomial at a rational q in (0,1)."""
    u, v = q.numerator, q.denominator
    assert 0 < u < v
    w = x * v**bound
    assert w.denominator == 1
    w = w.numerator
    ans = []
    inv = pow(u, -1, v)
    z = pow(inv, bound, v)
    for j in range(bound, -1, -1):
        b = w * z % v
        assert b in (0, 1)
        if b:
            ans.append(j)
            w -= u**j
        w, rem = divmod(w, v)
        assert rem == 0
        z = z * u % v
    assert w == 0
    return tuple(reversed(ans))


def decode_square(e, q, bound, value, c=(1, 2)):
    """Decode counts with orders zero and one at 2. Skip rational squares."""
    if not isinstance(value, Radical):
        return None
    r = [(a, b) for a, b in value.terms if b != 1]
    if not r:
        return None
    ((coeff, rad),) = r
    S = sum(a for a, b in value.terms if b == 1)
    P = coeff**2 * rad / 4
    assert valuation_two(P) % 2
    diff = rational_sqrt(S * S - 4 * P)
    assert diff is not None
    A, B = (S + diff) / 2, (S - diff) / 2
    if valuation_two(A) % 2:
        A, B = B, A
    assert valuation_two(A) == 2 * valuation_two(e[0])
    assert valuation_two(B) == 1 + 2 * valuation_two(e[1])
    a, b = A / (c[0] * e[0]), B / (c[1] * e[1])
    # The square of the optimum price ratio is rational.
    s2 = c[1] * e[1] * a / (c[0] * e[0] * b)
    assert s2 != 1
    reverse = s2 < 1
    if reverse:
        s2 = 1 / s2
    # Sector bound also represents the final unbounded sector.
    j = 0
    while j < bound and s2 * q ** (2 * j + 2) > 1:
        j += 1
    assert s2 * q ** (2 * j) > 1
    assert j == bound or s2 * q ** (2 * j + 2) < 1
    u, v = digits(a, q, bound), digits(b, q, bound)
    assert len(u) == e[0] and len(v) == e[1]
    return (-j - 1 if reverse else j), (u, v)


def sweep(e, bound, oracle):
    """Cover both directions by changing which branch is doubled."""
    sectors = {}
    calls = 0
    walls = 0
    for q in grid(e, bound):
        assert valuation_two(q - 1) > max(map(valuation_two, e))
        model = oracle(q)
        for step in (1, -1):
            sq = model((1, 2)[::step])
            calls += 1
            obs = decode_square(e[::step], q, bound, sq)
            if obs is None:
                walls += 1
                continue
            j, pv = obs
            k = j if step > 0 else -j - 1
            pair = pv[::step]
            assert sectors.setdefault(k, pair) == pair
    assert sorted(sectors) == list(range(-bound - 1, bound + 1))
    return sectors, calls, walls


def one_discount(e, bound, oracle):
    m = 4
    while m * (m.bit_length() - 1) < 8 * (bound + 1):
        m += 1
    h = 1 << max(e).bit_length()
    q = F(2 * m * h + 1 - h, 2 * m * h + 1)
    oracle = oracle(q)
    sectors = {}
    calls = 0
    max_c = 0
    for j in range(2, (20 * m).bit_length()):
        for i in (0, 1):
            for n in range(8 * m + i + 1, 24 * m + 1, 4):
                c = (n, 2**j + 2 - i)[:: 1 - 2 * i]
                assert c[0] % 2 and c[1] % 4 == 2
                max_c = max(max_c, *c)
                calls += 1
                obs = decode_square(e, q, bound, oracle(c), c)
                if obs is not None:
                    t, pair = obs
                    assert sectors.setdefault(t, pair) == pair
    assert sorted(sectors) == list(range(-bound - 1, bound + 1))
    print(f"One discount {q}. {calls} tagged calls, copies <= {max_c}.")
    return sectors


def read_h(e, ell, sectors):
    L = lcm(*e)
    g = tuple(max(0, t) * L // h for t, h in zip(ell, e))
    j = max(min(sectors), min(max(sectors), g[1] - g[0]))
    return sum(
        max(0, (v - p + L - 1) // L) for v, group in zip(g, sectors[j]) for p in group
    )


def matching(N, crossed, q):
    """The 7+7 example. Merge the six slope changes without enumerating bases."""
    a = 7 * N + 2
    b = 14 * N - 3
    pairs = [(0, 0, 14 * N), (7 * N + 1, 7 * N + 1, 21 * N + 2)]
    for i in (0, 1):
        r, s = a + i, b + (i ^ crossed)
        pairs.extend([(r, s, r + s + 7), (s, r, r + s + 7)])
    pivots = {s - r for r, s, _ in pairs}
    lines = []
    p = [q**i for i in range(14 * N + 7)]
    for wall in [min(pivots) - 1, *sorted(pivots)]:
        x = y = p[-1]
        for r, s, d in pairs:
            u, v = (r, d - r) if wall < s - r else (d - s, s)
            x += p[u]
            y += p[v]
        lines.append((x, y))
    return TwoBranches((7, 7), lines)


def test_two():
    e = (7, 7)
    q = F(19, 21)
    x, y = matching(1, False, q)((1, 2)), matching(1, True, q)((1, 2))
    assert decode_square(e, q, 20, x)[0] == 1 and decode_square(e, q, 20, y) is None
    assert isinstance(y, F) and (Radical.scalar(y) - x).sign() > 0
    print(
        "q=19/21. The (1,2) readings differ, first square irrational, second rational."
    )
    for crossed in (False, True):
        for q in (F(1, 2), F(5, 9), F(16, 17), F(99, 101)):
            x, y = matching(1, crossed, q), matched_levels(1, crossed, 1 / q)
            for c in ((1, 1), (1, 2), (2, 1), (1, 1331), (97, 31)):
                assert x(c) == y(c)
        # The individual pivot orders are at most 20 by the six block triples.
        s, calls, walls = sweep(
            e, 20, lambda q, crossed=crossed: matching(1, crossed, q)
        )
        assert (
            one_discount(e, 20, lambda q, crossed=crossed: matching(1, crossed, q)) == s
        )
        H = read_h(e, (10, 12), s)
        assert H == 6 + crossed
        assert sum(sum(v) for v in s[0]) == 189
        # Independent coefficient ranks of the matched ring at all 225 levels.
        a, b = 9, 11
        rows = [({0: 1}, {0: 1}), ({8: 1}, {8: 1})]
        for i in (0, 1):
            low, high = {a + i: 1}, {b + (i ^ crossed): 1}
            rows.extend([(low, high), (high, low)])
        for h in product(range(15), repeat=2):
            assert read_h(e, h, s) == hilbert(e, rows, h)
        print(
            f"7+7 crossed={crossed}, H(10,12)={H}. {calls} calls, {walls} skipped, {len(s)} sectors, 225 checks, copies <= 2."
        )

    # Unequal sizes. Two cusps from the branch filtration paper.
    e = (2, 3)

    def cusps(q):
        p = lambda i, j: 9 * i * (i - 1) // 2 + 8 * j * (j - 1) // 2 + 8 * i * j
        lines = []
        for pair in combinations(range(5), 2):
            i = j = 0
            a = b = F(0)
            for h in range(5):
                if h in pair:
                    a += q ** (p(i + 1, j) - p(i, j))
                    i += 1
                else:
                    b += q ** (p(i, j + 1) - p(i, j))
                    j += 1
            lines.append((a, b))
        return TwoBranches(e, lines)

    s, calls, walls = sweep(e, 33, cusps)
    assert one_discount(e, 33, cusps) == s
    assert sum(sum(v) for v in s[0]) == 81
    rows = [({3 * i: 1}, {4 * i: 1}) for i in range(5)]
    for h in product(range(25), range(37)):
        assert read_h(e, h, s) == hilbert(e, rows, h)
    print(
        f"2+3 cusps. {calls} calls, {walls} skipped, {len(s)} sectors, 925 checks, copies <= 2."
    )


def test_three():
    # Only the first three columns (one per branch) change independence.
    uniform = Matrix([[1, j, j * j] for j in range(1, 7)]).T
    circuit = uniform.copy()
    circuit[:, 2] = uniform[:, 0] + uniform[:, 1]
    triples = set(combinations(range(6), 3))
    for W in (uniform, circuit):
        dependent = {T for T in triples if W[:, T].det() == 0}
        assert dependent == ({(0, 1, 2)} if W == circuit else set())
    for e in (3, 4, 7):
        for N in (1, 2, 5, 10, 20):
            n = [N, N + 2, 2 * N + 4]
            a = [e * u + 1 for u in n]
            T = [e * (u + 1) for u in n]
            defect = (4 * e - 2) * N + 9 * e - 8
            dim = []
            for W in (uniform, circuit):
                rows = [({0: 1}, {0: 1}, {0: 1})]
                rows += [
                    tuple(
                        {v: int(W[j, i]), v + 1: int(W[j, i + 3])}
                        for i, v in enumerate(a)
                    )
                    for j in range(3)
                ]
                assert sum(T) - hilbert([e] * 3, rows, T) == defect
                dim.append(hilbert([e] * 3, rows, [x + 1 for x in a]))
            assert dim == [2 * N + 8, 2 * N + 7]
            # At a minimizing uniform price, all three high columns strictly
            # beat all low columns. Thus the competing minimum is smaller.
            L = 4 * e * (N + 5)
            q = F(L - 1, L)
            b = [
                (F(1) if i == 2 else q ** T[i])
                + q ** a[i]
                + q ** (a[i] + 1 + e)
                + sum(q ** (T[i] + j) for j in range(3, e))
                for i in range(3)
            ]
            c = [ceil(L * h * q ** (-2 * e * u) / e) for h, u in zip(b, n)]
            y2 = [e * k / h for k, h in zip(c, b)]
            assert max(y2[:2]) < y2[2]
            score = [q ** (2 * t) * y for t, y in zip(a, y2)]
            assert min(score) > q**2 * max(score)
            assert max(c) < 4 * L + 1
            floor = (e * (N + 3) - 2) // (3 * e + 2)
            assert c[2] > floor
            if N in (1, 20):
                print(
                    f"Index {e}, N={N}, defect {defect}, H={dim}. Lower bound {floor + 1} at any discount, separated at {c}."
                )


if __name__ == "__main__":
    test_two()
    test_three()
