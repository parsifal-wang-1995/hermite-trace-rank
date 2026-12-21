"""Critical points coalescing on a variance hyperplane, in local coordinates.

Labels are bit masks of negative coordinates. Each projective sign class
has a representative with last bit zero. When p is even, balanced sign
classes also have a second lift. All calculations are over Q. The two
Smith computations use different inputs: degrees of sign characters, or
an explicit solution series followed by valuation pivots.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, gcd
from random import Random

from sympy import QQ
from sympy.polys.rings import ring

O, t = ring("s", QQ)


def directions(p):
    return range(1 << (p - 1))


def sheets(p):
    return [s for s in range(1 << p) if s < 1 << (p - 1) or 2 * s.bit_count() == p]


def project(p, s):
    return s if s < 1 << (p - 1) else s ^ ((1 << p) - 1)


def folded(p, u, v):
    h = (u ^ v).bit_count()
    return min(h, p - h)


def rank(rows):
    """Fraction-free row reduction on a small integer matrix."""
    basis = {}
    for row in rows:
        v = list(row)
        for j, x in enumerate(v):
            if not x:
                continue
            old = basis.get(j)
            if old is None:
                c = gcd(*v[j:])
                basis[j] = [a // c for a in v]
                break
            for k in range(j, len(v)):
                v[k] = v[k] * old[j] - x * old[k]
    return len(basis)


def characters(p, d, points):
    """Homogeneous degree d on representatives with last bit zero."""
    if d < 0:
        return []
    if d >= p - 1:
        return [[int(i == j) for i in points] for j in points]
    return [
        [1 - 2 * ((s & mask).bit_count() % 2) for s in points]
        for mask in directions(p)
        if mask.bit_count() <= d
    ]


def split(p, labels):
    unram = [u for u in labels if 2 * u.bit_count() != p]
    balanced = [u for u in labels if 2 * u.bit_count() == p]
    assert len(labels) == len(set(labels))
    directions = sorted({project(p, u) for u in labels})
    return unram, balanced, directions


def colength(p, labels):
    """Lengths of the normalization defect and the missing-sheet correction."""
    _, b, d = split(p, labels)
    if not d:
        return 0
    h = [characters(p, j, d) for j in range(p)]
    dims = [rank(a) for a in h]
    base = sum(len(d) - m for m in dims)
    if p % 2:
        return base
    singles = [x for x in b if (x ^ ((1 << p) - 1)) not in b]
    pairs = (len(b) - len(singles)) // 2
    missing = []
    for v in singles:
        i = d.index(project(p, v))
        sign = 1 if d[i] == v else -1
        unit = [int(j == i) for j in range(len(d))]
        missing.append(unit + [-sign * x for x in unit])
    removed = 0
    zero = [0] * len(d)
    for j in range(1, p):
        vectors = [row + zero for row in h[j]] + [zero + row for row in h[j - 1]]
        removed += rank(vectors + missing) - dims[j] - dims[j - 1]
    return 2 * base + pairs - removed


def by_degrees(p, labels):
    """Rank of the base-changed image through every truncation."""
    u, b, d = split(p, labels)
    order = {a: i for i, a in enumerate(d)}
    ui = [order[i] for i in u]
    bi = [(order[project(p, i)], 1 if project(p, i) == i else -1) for i in b]

    @cache
    def block(j, use_f, use_g):
        rows = []
        a = ui if use_f else []
        c = ui if use_g else []
        for v in characters(p, j, d):
            rows.append([v[i] for i in a] + [0] * len(c) + [v[i] for i, _ in bi])
        for v in characters(p, j - 1, d):
            rows.append([0] * len(a) + [v[i] for i in c] + [v[i] * o for i, o in bi])
        return rank(rows)

    cumulative = [0]
    for level in range(1, 2 * p + 2):
        if p % 2:
            value = sum(rank(characters(p, j, d)) for j in range(level))
        else:
            value = sum(
                block(j, 2 * j < level, 0 < j and 2 * j - 1 < level)
                for j in range(level)
            )
        cumulative.append(value)
        if value - cumulative[-2] == len(labels):
            break
    counts = [0] + [
        cumulative[j] - cumulative[j - 1] for j in range(1, len(cumulative))
    ]
    assert counts[-1] == len(labels)
    assert counts == sorted(counts)
    return tuple(
        j - 1 for j in range(1, len(counts)) for _ in range(counts[j] - counts[j - 1])
    )


def full_orders(p):
    if p % 2:
        return tuple(j for j in range(p) for _ in range(comb(p - 1, j)))
    # (1+z²)^(p-1) + (1+z)B(z) - B(z²)
    values = Counter({2 * j: comb(p - 1, j) for j in range(p)})
    prev = 0
    for j in range(p // 2):
        now = comb(p - 1, j)
        values[j] += now - prev
        values[j + 1] += now - prev
        values[2 * j] -= now - prev
        prev = now
    return tuple(sorted(values.elements()))


@cache
def solution(p, q, m):
    """M h = n - sqrt(n² + q epsilon - q (T0+epsilon) h²).

    T = T0/(1-s^e), e=1 in odd dimension and 2 in even dimension.
    """
    power = 1 if p % 2 else 2
    if m == 0:
        return t
    n = p + q
    a = p * (2 * q + p)
    h = [QQ.zero]
    sq = [QQ.zero]
    for j in range(1, 2 * p + 2):
        v = sum((h[i] * h[j - i] for i in range(1, j)), QQ.zero)
        sq.append(v)
        rhs = (a + m * m) * v - a * int(j == power)
        if j >= power:
            rhs += 2 * n * m * h[j - power] - m * m * sq[j - power]
        h.append(rhs / QQ(2 * n * m))
    x = sum((t**i * b for i, b in enumerate(h)), O.zero)
    result = (
        -2 * n * m * x * (1 - t**power)
        + (a + m * m * (1 - t**power)) * x**2
        - a * t**power
    )
    assert not result % (t ** (2 * p + 2))
    return x


def values(p, q, labels):
    return [
        tuple(
            solution(p, q, p - 2 * s.bit_count()) * (1 - 2 * ((s >> i) & 1))
            for i in range(p)
        )
        for s in labels
    ]


def pivots(points, precision, *, column_shifts=None):
    """Generate the kernel of evaluation at the chosen pivot after each step.

    Its generators are the eliminated rows and the products of the pivot
    row by coordinate differences. Optional nonnegative shifts multiply
    every evaluation on a sheet by the same power of t.
    All divisors after taking out the pivot
    order are units, so no precision loss occurs.
    """
    if not points:
        return ()
    n = len(points)
    if column_shifts is None:
        column_shifts = [0] * n
    assert len(column_shifts) == n and min(column_shifts) >= 0
    rows = [[t**w for w in column_shifts]]
    out = []

    def order(w):
        return min((m[0] for m in w), default=precision)

    def shift(w, k):
        assert all(m[0] >= k for m in w)
        return O.from_dict(
            {(m[0] - k,): v for m, v in w.items() if m[0] - k < precision}
        )

    while n:
        i = min(range(len(rows)), key=lambda j: min(map(order, rows[j])))
        row = rows.pop(i)
        j = min(range(n), key=lambda j: order(row[j]))
        e = order(row[j])
        assert e < precision
        out.append(e)
        if n == 1:
            break
        # Normalize the pivot to s^e. Unremoved unit factors can make
        # the sizes of rational coefficients grow exponentially.
        unit = shift(row[j], e)
        inv = O.zero
        for l in range(precision - e):
            coefficient = (unit * inv).get((l,), QQ.zero)
            inv += t**l * (QQ(int(l == 0)) - coefficient) / unit[(0,)]
        row = [shift(x * inv, 0) for x in row]
        assert row[j] == t**e
        nxt = []
        for u in rows:
            factor = shift(u[j], e)
            v = [
                y - shift(factor * x, 0)
                for a, (x, y) in enumerate(zip(row, u))
                if a != j
            ]
            if any(v):
                nxt.append(v)
        for k in range(len(points[j])):
            v = [
                shift(x * (p[k] - points[j][k]), 0)
                for a, (x, p) in enumerate(zip(row, points))
                if a != j
            ]
            if any(v):
                nxt.append(v)
        points = points[:j] + points[j + 1 :]
        n -= 1
        rows = nxt
    assert out == sorted(out)
    return tuple(out)


def rectangle(a, b, c, d):
    """Affine dependence of a four-set of sign vectors."""
    if a ^ b ^ c ^ d:
        return False
    x, y, z = (a ^ v for v in (b, c, d))
    return not ((x & y) and (x & z) and (y & z))


def pair_counts(p):
    # Enumerate rectangles once by their two diagonals, also on the middle slice.
    for layer in (False, True) if not p % 2 else (False,):
        points = (
            [v for v in range(1 << p) if 2 * v.bit_count() == p]
            if layer
            else list(directions(p))
        )
        sums = {}
        for x, y in combinations(points, 2):
            sums.setdefault((x & y, x ^ y), []).append((x, y))
        freq = Counter()
        for pairs in sums.values():
            for a, b in combinations(pairs, 2):
                rect = tuple(sorted((*a, *b)))
                assert rectangle(*rect)
                freq.update(combinations(rect, 2))
        for x, y in combinations(points, 2):
            d = (x ^ y).bit_count()
            if layer:
                k = p // 2
                assert not d % 2
                d //= 2
                val = comb(2 * d, d) // 2 + comb(2 * (k - d), k - d) - 2
            else:
                val = (1 << (p - 1 - d)) + (1 << (d - 1)) - 2
            assert freq[x, y] == val
    print("rectangle counts", p, "verified")


def four_case():
    p = 4
    # In centered coordinates, followed by an invertible change of
    # parameter and scale, the exact eleven sections are these polynomials.
    singles = [1 << i for i in range(4)]
    axes = [3, 5, 6]
    inner = [0, *[project(p, v) for v in singles]]
    outer = [a for b in axes for a in (b, 15 ^ b)]
    points = [(O.zero,) * 3]
    for v in singles:
        points.append(tuple((1 - 2 * bool(b & v)) * t**2 for b in axes))
    for v in outer:
        points.append(
            tuple(t * int(project(p, v) == b) * (1 if v == b else -1) for b in axes)
        )
    assert sorted(inner + outer) == sheets(4)
    seen = {}
    for mask in range(1 << 11):
        selected = [i for i in range(11) if mask >> i & 1]
        labels = [(inner + outer)[i] for i in selected]
        check = colength(p, labels)
        orders = pivots([points[i] for i in selected], 9)
        assert sum(orders) == check
        # The exact formula for all jets can be checked on representatives.
        key = (mask & 31, *(sum(v in labels for v in (b, b ^ 15)) for b in axes))
        if key not in seen:
            assert by_degrees(4, labels) == orders
        if key in seen:
            assert seen[key] == check
        seen[key] = check
    assert len(seen) == 864
    print(
        "All 2048 restrictions in p=4 checked, 864 patterns before permuting coordinates."
    )


def recognition(p, group):
    """Recognize a projective four-circuit using only low orders."""
    u, b, d = split(p, group)
    assert len(d) == 4
    if p % 2:
        return colength(p, group) > 3
    if u:
        return colength(p, group) > len(u) + 2
    mask = (1 << p) - 1
    return any(colength(p, g) > 3 for g in product(*[(x, x ^ mask) for x in b]))


def family(p, rng, extended):
    all_s = sheets(p)
    predicted = full_orders(p)
    actual = by_degrees(p, all_s)
    assert actual == predicted
    assert colength(p, all_s) == sum(actual)
    print(
        "p",
        p,
        "length",
        len(all_s),
        "delta",
        sum(actual),
        "orders",
        dict(Counter(actual)),
    )
    groups = [tuple(all_s)] if p <= 5 or (extended and p <= 6) else []
    for _ in range(24 if extended else 8):
        a = rng.sample(all_s, min(len(all_s), rng.randrange(1, 10)))
        groups.append(tuple(a))
    for j, g in enumerate(groups):
        orders = by_degrees(p, g)
        assert colength(p, g) == sum(orders)
        assert pivots(values(p, j % 4 + 1, g), 2 * p + 1) == orders
    if p >= 4:
        samples = (
            list(combinations(directions(p), 4))
            if p <= 5
            else [tuple(rng.sample(directions(p), 4)) for _ in range(150)]
        )
        for s in samples:
            assert recognition(p, s) == rectangle(*s)
        if p % 2 == 0:
            for u, v in combinations([w for w in all_s if 2 * w.bit_count() == p], 2):
                assert (colength(p, [0, u, v]) == 3) == (u ^ v == (1 << p) - 1)
    if p >= 5:
        a = [0, 1, 2, 3]
        b = [0, 1, 2, 4]
        assert recognition(p, a)
        assert not recognition(p, b)
    pair_counts(p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    rng = Random(704)
    for p in range(3, 8 if args.extended else 7):
        family(p, rng, args.extended)
    if args.extended:
        four_case()


if __name__ == "__main__":
    main()
