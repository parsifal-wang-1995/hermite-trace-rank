"""Finite tests of the branch index classification in Part XVII.

Use independent determinant and truncation calculations and exact prices.
The finite tests do not establish any of the asymptotic statements.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm

from branch_filtrations import hilbert, orders, quota_lists, u, vector_rows
from sympy import Matrix


def curve(indices, depths, marked, plus):
    """Realize a one-basis change. Marked lists a branch and a power index."""
    e = indices
    modes = [(i, j) for i, m in enumerate(e) for j in range(m)]
    r = len({x for x, y in marked})
    assert r in (2, 3)
    V = Matrix([[k**j for k in range(1, len(marked) + 1)] for j in range(r)])
    if not plus:
        V[:, r - 1] = V[:, 0] if r == 2 else V[:, 0] + V[:, 1]
    for K in combinations(range(len(marked)), r):
        assert bool(V[:, K].det()) == (plus or K != tuple(range(r)))
    basis = [marked[i] for i in V.rref()[1]]
    anchor = next(a for a in modes if a not in marked and a[1] == 0 and depths[a[0]] == max(depths))
    rows = [tuple(1 for _ in e)]
    for k in range(r):
        row = [0] * len(e)
        for h, (i, j) in enumerate(marked):
            row[i] += V[k, h] * u ** (e[i] * depths[i] + j)
        rows.append(tuple(row))
    for i, j in modes:
        if (i, j) in basis or (i, j) == anchor:
            continue
        row = [0] * len(e)
        row[i] = u ** (e[i] * (depths[i] + 1) + j)
        rows.append(tuple(row))
    return rows


def shifted(d, w, k):
    values = {
        a: h - sum(i * j for i, j in zip(a, w, strict=True)) for a, h in d.items() if sum(a) == k
    }
    m = min(values.values())
    return {a for a, v in values.items() if v == m}


def expose(d, quota):
    """Construct integer log prices by the necessary one-exchange bounds."""
    w = [0] * len(quota)
    for _ in range(len(w)):
        for i, j in permutations(range(len(w)), 2):
            other = list(quota)
            other[i] -= 1
            other[j] += 1
            if tuple(other) in d:
                w[j] = min(w[j], w[i] + d[tuple(other)] - d[quota])
    w = [a - min(w) for a in w]
    assert quota in shifted(d, w, sum(quota))
    return w


def greedy(e, h, w, q, first=None):
    """An actual supporting slope at integral or half-integral shifts."""
    branches = [i for i, m in enumerate(e) for _ in range(m)]
    S = 0
    b = [F(0)] * len(e)
    for step in range(len(branches)):
        value, i, a = min(
            (h[S | 1 << i] - h[S] - w[j], i, j) for i, j in enumerate(branches) if not S >> i & 1
        )
        if step == 0 and first is not None:
            i, a = sum(e[:first]), first
            assert value == h[1 << i] - w[a]
        b[a] += q ** (h[S | 1 << i] - h[S])
        S |= 1 << i
    return b


def balanced(e, h, d):
    n = len(e)
    l = (1,) * n
    w = expose(d, l)
    i, j = sorted(range(n), key=w.__getitem__)[-2:]
    w[j] = w[i]
    assert l in shifted(d, w, n)
    hits = 0
    for q in (F(1, 2), F(9, 10), F(127, 128)):
        i, j = sorted(range(n), key=w.__getitem__)[-2:]
        b = greedy(e, h, w, q)
        if b[i] > b[j]:
            i, j = j, i
        y = w.copy()
        y[i] += min(
            cost - d[l] - sum((a - 1) * t for a, t in zip(Q, w, strict=True))
            for Q, cost in d.items()
            if sum(Q) == n and Q[i] == 2
        )
        assert l in shifted(d, y, n)
        found = False
        labels = tuple(range(2 * len(e)))
        for order in permutations(labels):
            if (
                order[0] != 2 * i
                or sum(c // 2 == i for c in order[:n]) != 2
                or sum(c // 2 == j for c in order[:n]) > 1
            ):
                continue
            S = 0
            slope = [F(0)] * n
            for x in order:
                val = h[S | 1 << x] - h[S]
                if any(
                    val - y[x // 2] > h[S | 1 << k] - h[S] - y[k // 2]
                    for k in labels
                    if not S >> k & 1
                ):
                    break
                slope[x // 2] += q**val
                S |= 1 << x
            else:
                found = True
                assert slope[i] * q ** (-2 * y[i]) >= slope[j] * q ** (-2 * y[j])
                hits += 1
                break
        assert found
    return hits


def contracted(e, h):
    """Test both ways to allocate the first pivot when a singleton is present."""
    assert e[0] == 1
    P = max(h.values())
    counts = [0, 0]
    for i, j in ((1, 2), (2, 1)):
        for k in range(P + 1):
            price = [0, 0, 0]
            price[0] = price[i] = F(2 * k + 1, 2)
            for q in (F(2, 3), F(99, 100)):
                b = greedy(e, h, price, q, 0)
                alt = greedy(e, h, price, q, i)
                assert b[0] == 1 and alt[i] >= 1 and b[j] == alt[j]
                assert alt[0] + alt[i] == 1 + b[i]
                for kappa in (e[i], 2 * e[i]):
                    beta = min(e[i] / b[i], (e[i] + kappa) / (1 + b[i]))
                    c1 = q ** (-2 * k - 1) / beta
                    c0 = kappa * c1
                    if c0 >= q ** (-2 * k - 1):
                        counts[0] += 1
                        assert beta == e[i] / b[i]
                    else:
                        counts[1] += 1
                        s = c0 * q ** (2 * k + 1)
                        assert alt[0] <= s <= 1
                        assert (1 + b[i] - s) * beta == e[i]
                    c2 = b[j] / e[j]
                    assert c1 / c2 == q ** (-2 * k - 1) * e[j] / (beta * b[j])
    return counts


def case(e, N, marks):
    m = len({i for i, j in marks})
    primary, secondary = marks[:m], marks[m:]
    powers = [(i, j) for i, k in enumerate(e) for j in range(k)]
    ell = [k * l + 1 for k, l in zip(e, N, strict=True)]
    for i, j in primary:
        ell[i] += j
    results = []
    for plus in (True, False):
        rows = curve(e, N, marks, plus)
        h = orders(e, rows, False)
        d = {a: min(L) for a, L in quota_lists(e, h).items()}
        for l in d:
            expose(d, l)
        H = hilbert(e, vector_rows(rows), ell)
        assert H == max(N) + m + int(plus)
        res = []
        if set(e) == {2}:
            res = [balanced(e, h, d)]
        if e[0] == 1 and len(e) == 3:
            res = contracted(e, h)
        results.append((h, d, H, res))
    for mask, a in results[0][0].items():
        Fset = {powers[i] for i in range(len(powers)) if mask >> i & 1}
        changes = (
            set(primary) <= Fset
            and not (set(secondary) & Fset)
            and any(j == 0 and (i, j) not in marks for i, j in Fset)
        )
        assert results[1][0][mask] - a == lcm(*e) * changes
    print(e, len(d), "quotas", ell, [(H, checks) for _, _, H, checks in results])
    return results


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    case((2, 2, 2), (1, 4, 12), [(0, 0), (1, 0), (2, 1), (0, 1), (1, 1)])
    case((2, 2, 1, 1), (1, 4, 12, 12), [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)])
    for e in [(1, 2, 2), (1, 2, 3), (1, 3, 3)]:
        case(e, (9, 2, 9), [(1, 0), (2, 0), (1, 1), (2, 1)])
