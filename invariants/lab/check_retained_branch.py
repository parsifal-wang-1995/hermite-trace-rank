"""Check the compulsory-singleton obstruction and the coprime alternative.

The weighted constant matrices compute every determinant order by residue
rank. A separate ring calculation works directly in truncated branch
coordinates. The finite spectrum enumeration checks the limiting equality
criterion, not the asymptotic constants.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm

from branch_filtrations import hilbert
from check_branch_counts import expose
from flint import fmpq_mat


def ranks(rows, weights, fields):
    """If row and column powers factor, minimum minors reduce to ranks."""
    n = len(fields)
    table = {}
    for columns in (c for size in range(n + 1) for c in combinations(range(n), size)):
        mask = sum(1 << a for a in columns)
        if mask == 0:
            table[mask] = 0
            continue
        rank = 0
        cost = sum(fields[a] for a in columns)
        for depth in sorted(set(weights)):
            sub = [
                [row[i] for i in columns]
                for row, w in zip(rows, weights, strict=True)
                if w <= depth
            ]
            new = fmpq_mat(sub).rank()
            cost += depth * (new - rank)
            rank = new
        assert rank == len(columns)
        table[mask] = cost
    return table


def generators(e, f, N, b):
    indices = (1, e, f)
    g = gcd(e, f)
    assert g > 1 and e >= 3
    L = lcm(*indices)
    modes = [(i, j) for i, h in enumerate(indices) for j in range(h)]
    high = [j for j in range(e) if j % g]
    marked = [(i, j) for j in high[:2] for i in (1, 2)]
    depths = (0, N, N + 8)
    fields = []
    rows = []
    weights = []
    for i, j in modes:
        base = 1 if j % g == 0 else depths[i]
        fields.append(L * base + L * j // indices[i])

    def add(entries, cost=0):
        weights.append(cost * L)
        rows.append([entries.get(m, 0) for m in modes])

    zeros = [(i, 0) for i in range(3)]
    add(dict.fromkeys(zeros, 1), -1)
    add({(1, 0): 1})
    add(dict.fromkeys(marked, 1))
    add({(0, 0): 1, **dict(zip(marked, [0, b, 2, 3], strict=True))})
    for m in modes:
        add({m: 1}, int(not m[1] or m[1] % g != 0))

    raw = []
    for row, w in zip(rows, weights, strict=True):
        polys = [{} for _ in indices]
        for col, ((i, j), coeff) in enumerate(zip(modes, row, strict=True)):
            if not coeff:
                continue
            power = (fields[col] + w) * indices[i] // L
            assert power % indices[i] == j
            polys[i][power] = coeff
        raw.append(polys)
    return modes, marked, raw, ranks(rows, weights, fields)


def product_closure(rows, e, precisions):
    """Check multiplication of the generators modulo an included tail."""

    def prod(A, B):
        out = {}
        for a, x in A.items():
            for b, y in B.items():
                out[a + b] = out.get(a + b, 0) + x * y
        return out

    extra = [
        [prod(a, b) for a, b in zip(f, g, strict=True)]
        for f, g in combinations_with_replacement(rows, 2)
    ]
    assert hilbert(e, rows, precisions) == hilbert(e, rows + extra, precisions)


def check(e, f, N=4):
    indices = (1, e, f)
    n = sum(indices)
    L = lcm(e, f)
    pair = []
    ell = (0, e * N + 2, f * (N + 8) + 2)
    for b in (1, 0):
        modes, marked, raw, h = generators(e, f, N, b)
        tails = (2, e * (N + 1), f * (N + 9))
        product_closure(raw, indices, tails)
        defect = sum(tails) - hilbert(indices, raw, tails)
        assert h[(1 << n) - 1] == L * defect + (e + f - 2) * L // 2
        values = {}
        for mask, order in h.items():
            quota = tuple(
                sum(1 for k, (i, j) in enumerate(modes) if i == a and mask >> k & 1)
                for a in range(3)
            )
            values[quota] = min(order, values.get(quota, order))
        for quota in values:
            expose(values, quota)
        pair.append((h, values, hilbert(indices, raw, ell)))
    for mask, plus in pair[0][0].items():
        S = {m for j, m in enumerate(modes) if mask >> j & 1}
        changed = S & set(marked) == set(marked[:2]) and not {(0, 0), (2, 0)} <= S
        assert pair[1][0][mask] - plus == L * changed
    changes = [a for a, v in pair[0][1].items() if v != pair[1][1][a]]
    assert changes and all(q[0] == 0 for q in changes)
    assert pair[0][2] == pair[1][2] + 1
    print(
        indices,
        "defect",
        defect,
        "minors",
        1 << n,
        "changed quotas",
        changes,
        "H",
        ell,
        pair[0][2],
        pair[1][2],
    )
    return len(changes)


def endpoint_test(f, N):
    # The deleted pair has even powers at depth one and odd powers at N.
    # As N grows the normalized low fraction tends to 1/2 on each side.
    from check_branch_counts import greedy

    e = (2, f)
    L = lcm(*e)
    costs = [L * (N if j % 2 else 1) + L * j // a for a in e for j in range(a)]
    h = {}
    d = {}
    for mask in range(1 << len(costs)):
        v = sum(z for i, z in enumerate(costs) if mask >> i & 1)
        if mask & 5:
            v -= L
        h[mask] = v
        key = ((mask & 3).bit_count(), (mask >> 2).bit_count())
        d[key] = min(v, d.get(key, v))
    T = h[(1 << len(costs)) - 1]
    q = Fraction(2 * T, 2 * T + 1)
    for k in range(2, f + 1):
        lo, hi = d[1, k - 1] - d[0, k], d[2, k - 2] - d[1, k - 1]
        l = 1 + f // 2
        side = -1 if k >= l else 1
        w = lo if side < 0 else hi
        offered = Fraction(w) + Fraction(side, 2)
        keys = [(r, k - r) for r in range(3)]
        at = min(d[a] - w * a[0] for a in keys)
        assert d[1, k - 1] == at + w
        assert min(keys, key=lambda a: d[a] - offered * a[0])[0] == 1 + side
        b = greedy(e, h, (offered, 0), q)
        ratio = q ** (-2 * w) * b[0] * f / (2 * b[1])
        assert abs(ratio - 1) > Fraction(1, 1000)
    # At a price near zero the two normalized slope means can instead approach one another.
    b = greedy(e, h, (Fraction(1, 2), 0), q)
    return abs((b[0] / 2) / (b[1] / f) - 1)


def limiting_lists():
    # Equality of the two empirical distributions forces each atom
    # mass to belong to (1/g)Z. Count all possible ordered multiplicity
    # patterns with a zero atom and at least one other atom.
    count = 0
    for e in range(2, 26):
        for f in range(e, 26):
            atoms = [Fraction(a, e) for a in range(1, e) if a * f % e == 0]
            assert atoms == [Fraction(j, gcd(e, f)) for j in range(1, gcd(e, f))]
            if e == 2 and atoms:
                assert atoms == [Fraction(1, 2)]
                l = 1 + f // 2
                for size in range(2, f + 1):
                    if size >= l:
                        assert size > f // 2
                    else:
                        assert size < l + 1
            count += 1
    print("Common atom masses and endpoint alternatives verified on", count, "index pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    checks = sum(check(*pair) for pair in [(3, 3), (3, 6), (4, 4), (4, 6)])
    print("Total changed quota entries", checks)
    limiting_lists()
    for f in (2, 4, 6, 8):
        a, b, c = (endpoint_test(f, N) for N in (4, 40, 400))
        assert a > b > c
    print("Both endpoint choices tested on 12 paired even-power examples.")
