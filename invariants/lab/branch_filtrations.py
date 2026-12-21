"""Compare branch filtrations, grouped orders and sheet-by-sheet minors.

A row is a tuple of univariate polynomials, one per branch. Compute
Fourier minors in Q[z]/Phi_L with a formal uniformizer and no complex
approximations. Separately compute the filtration by truncated rows.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, pairwise, permutations, product
from math import lcm, prod

from branch_prices import from_subsets, normalization_defect, recover_hilbert
from placed import bits
from sympy import Poly, cyclotomic_poly, symbols

u, z = symbols("u z")


def sign_of(p):
    return 1 if sum(a > b for i, a in enumerate(p) for b in p[i + 1 :]) % 2 == 0 else -1


def orders(e, rows, sheets):
    """Minimum full-column minor orders. If sheets=False work in the
    power modes before the Fourier transform (same scaling)."""
    L = lcm(*e)
    labels = [(i, j) for i, h in enumerate(e) for j in range(h)]
    n = len(labels)
    assert len(rows) == n

    @lru_cache(None)
    def cell(f, i, j):
        data = Poly(f, u)
        return [
            (m * L // e[i], (m * j * L // e[i]) % L if sheets else 0, int(c))
            for (m,), c in data.terms()
            if c and (sheets or m % e[i] == j)
        ]

    matrix = [[cell(row[i], i, j) for i, j in labels] for row in rows]
    cyc = Poly(cyclotomic_poly(L, z), z)

    @lru_cache(None)
    def nonzero(terms):
        if not any(terms):
            return False
        return not Poly(sum(c * z**k for k, c in enumerate(terms)), z).rem(cyc).is_zero

    def one(I, J):
        data = defaultdict(Counter)
        for order in permutations(J):
            factors = [matrix[i][j] for i, j in zip(I, order)]
            if any(not v for v in factors):
                continue
            sign = sign_of(order)
            for p in product(*factors):
                v = sum(x[0] for x in p)
                r = sum(x[1] for x in p) % L
                data[v][r] += sign * prod(x[2] for x in p)
        for v in sorted(data):
            if nonzero(tuple(data[v][k] for k in range(L))):
                return v
        return None

    result = {0: 0}
    for mask in range(1, 1 << n):
        J = list(bits(mask))
        values = (one(I, J) for I in combinations(range(n), len(J)))
        result[mask] = min(v for v in values if v is not None)
    return result


def quota_lists(e, orders):
    labels = [i for i, h in enumerate(e) for _ in range(h)]
    D = defaultdict(list)
    for mask, d in orders.items():
        chosen = [labels[k] for k in bits(mask)]
        D[tuple(chosen.count(i) for i in range(len(e)))].append(d)
    return D


def hilbert(e, rows, ell):
    """Dimension of the projected row module at precisions ell."""
    pivots = {}
    for row in rows:
        for step in range(max((a + h - 1) // h for a, h in zip(ell, e))):
            entries = []
            for f, h, a in zip(row, e, ell):
                entries.extend(f.get(j - step * h, 0) for j in range(max(a, 0)))
            for k, q in pivots.items():
                if x := entries[k]:
                    entries = [a - b * x for a, b in zip(entries, q)]
            if any(entries):
                j = next(i for i, x in enumerate(entries) if x)
                pivots[j] = [F(x, entries[j]) for x in entries]
    return len(pivots)


def vector_rows(rows):
    return [
        [{j: int(c) for (j,), c in Poly(f, u).terms() if c} for f in row]
        for row in rows
    ]


def priced(D, g):
    n = max(map(sum, D))
    minima = [
        min(d - sum(x * y for x, y in zip(r, g)) for r, d in D.items() if sum(r) == k)
        for k in range(n + 1)
    ]
    return [y - x for x, y in pairwise(minima)]


def check_grid(e, rows, sizes, uniform):
    L = lcm(*e)
    a = orders(e, rows, True)
    m = orders(e, rows, False)
    tables = quota_lists(e, a)
    D = {r: min(v) for r, v in tables.items()}
    assert D == {r: min(v) for r, v in quota_lists(e, m).items()}
    if uniform:
        assert all(len(set(v)) == 1 for v in tables.values())
    elements = vector_rows(rows)
    seen = set()
    count = 0
    for ell in product(*(range(t + 1) for t in sizes)):
        g = [x * L // h for x, h in zip(ell, e)]
        spectrum = priced(D, g)
        H = hilbert(e, elements, ell)
        assert H == sum(max(0, (-q + L - 1) // L) for q in spectrum)
        lower = [x - y for x, y in zip(ell, e)]
        assert H - hilbert(e, elements, lower) == sum(q < 0 for q in spectrum)
        score = {r: sum(x * y for x, y in zip(r, g)) - d for r, d in D.items()}
        seen.update(r for r, v in score.items() if v == max(score.values()))
        count += 1
    return D, a, count, seen


def plane():
    # t=u^2, y=u^3 on one branch and t=u^3, y=u^4 on the other.
    e = (2, 3)
    rows = [(u ** (3 * i), u ** (4 * i)) for i in range(5)]
    D, delta, count, _ = check_grid(e, rows, (24, 36), True)
    assert all(
        v == 9 * r * (r - 1) // 2 + 8 * s * (s - 1) // 2 + 8 * r * s
        for (r, s), v in D.items()
    )
    assert delta[31] == 81
    # Find active prices for every quota on the finer integer grid.
    found = set()
    for g1, g2 in product(range(37), repeat=2):
        vals = {r: r[0] * g1 + r[1] * g2 - v for r, v in D.items()}
        found.update(r for r, v in vals.items() if v == max(vals.values()))
    assert found == set(D)
    oracle = from_subsets(e, delta)
    assert normalization_defect(e, 2, oracle) == (12, 81)
    for ell in [(4, 7), (9, 12), (12, 17)]:
        assert recover_hilbert(e, 2, ell, oracle, 81) == hilbert(
            e, vector_rows(rows), ell
        )
    print(
        f"Plane union passed {count} precision pairs and all {len(D)} quotas, Δ=12, I=8."
    )


def composite():
    x = u**6 + u**7
    y = x**2 - u**12
    d, a, count, _ = check_grid((4,), [(1,), (x,), (y,), (x * y,)], (32,), False)
    e, b, _, _ = check_grid((4,), [(1,), (u**6,), (u**13,), (u**19,)], (32,), False)
    assert d == e and a[5] == 7 and b[5] == 13
    print(
        f"Composite order four: {count} levels, equal minima, orders {a[5]} vs {b[5]}."
    )


def common_prime():
    def curve(c):
        return [(1, 1), (u**4, 0), (u**3, c * u**3), (0, u**5)]

    e = (2, 2)
    d, a, count, _ = check_grid(e, curve(1), (10, 10), False)
    f, b, _, _ = check_grid(e, curve(2), (10, 10), True)
    assert d == f and a[5] == 4 and b[5] == 3
    print(f"Repeated prime two: {count} levels, equal minima, orders {a[5]} vs {b[5]}.")


def paired_rows(N, crossed, c):
    low = [7 * N + 2, 7 * N + 3]
    high = [14 * N - 3, 14 * N - 2]
    if crossed:
        high.reverse()
    r = 7 * N + 1
    rows = [(1, 1), (0, u ** (14 * N)), (u**r, c * u**r), (0, u ** (14 * N + 1))]
    for i, j in zip(low, high):
        rows.extend([(u**i, u**j), (u**j, u**i), (0, u ** (j + 7)), (u ** (j + 7), 0)])
    rows.extend([(u ** (14 * N + 6), 0), (0, u ** (14 * N + 6))])
    assert len(rows) == 14
    return vector_rows(rows)


def pairs():
    for N in (1, 2):
        values = []
        for crossed, c in product((False, True), (1, -1)):
            rows = paired_rows(N, crossed, c)
            levels = {
                (i, j): hilbert((7, 7), rows, (i, j))
                for i, j in product(range(14 * N + 1), repeat=2)
            }
            assert levels[(14 * N, 14 * N)] == 7 * N
            contact = min(
                i
                for a, b in rows
                for i in set(a) | set(b)
                if a.get(i, 0) != b.get(i, 0)
            )
            assert contact == 7 * N + (2 if c == 1 else 1)
            values.append(levels)
        s, r, t, v = values
        assert s == r and t == v
        assert all(s[i, j] == t[i, j] for i, j in s if i == j or not i or not j)
        key = 7 * N + 3, 14 * N - 2
        assert s[key] + 1 == t[key]
        print(
            f"Matched levels N={N}: {len(s)} grid pairs, Δ={21 * N}, H{key}={s[key]} vs {t[key]}."
        )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    plane()
    composite()
    common_prime()
    pairs()


if __name__ == "__main__":
    main()
