"""Sharpness of the coordinate threshold for separated covariance scores.

Switch the last sign in a cycle of pairs. The two models have different
ranks only at the transversals. Their joint laws on r-2 coordinates
coincide even when each intersection is split by negative index.
"""

from collections import Counter
from itertools import combinations, product

from morse_flags import Model, bits, subsets


def cycle(r, swap=False, clones=False):
    """All rows are positive on (1,2,4,...)."""
    v = tuple(1 << i for i in range(r))
    out = [v]
    for i in range(r):
        for slot in range(2):
            opposite = bool(slot) ^ (swap and i == r - 1)
            w = [0] * r
            w[i] = 1
            w[(i + 1) % r] = 1 if opposite else -1
            if sum(x * y for x, y in zip(v, w)) < 0:
                w = [-x for x in w]
            out.append(tuple(w))
    if clones:
        out += out[1::2]
    return out


def transversal(r):
    for v in product(range(2), repeat=r):
        yield sum(1 << (2 * i + 1 + b) for i, b in enumerate(v)), (-1) ** sum(v)


def difference(r):
    """Sum the predicted local changes of the multiset of leader maps."""
    n = 2 * r + 1
    d = Counter()
    for c, parity in transversal(r):
        first = next(bits(c))
        remain = c ^ (1 << first)
        for a in subsets(remain):
            if a != remain:
                row = [0] * n
                for i in bits(c):
                    row[i] = i if (1 << i) & a else first
                d[tuple(row)] += parity
        for a in subsets(c):
            if a != c:
                d[tuple(i if (1 << i) & a else 0 for i in range(n))] -= parity
    return Counter({k: c for k, c in d.items() if c})


def joint(delta, coordinates):
    d = Counter()
    for p, c in delta.items():
        d[len(set(p)), tuple(p[i] for i in coordinates)] += c
    return d


def closure(model, s):
    target = min(i for i in range(model.n) if model.r[s | 1 << i] == model.r[s])
    assert target == max(min(p[i] for i in bits(s)) for p in model.maps)
    return target


def run(r, full=True):
    a, b = [Model(cycle(r, swap)) for swap in (False, True)]
    diff = {s: t - u for s, (u, t) in enumerate(zip(a.r, b.r)) if t != u}
    assert diff == dict(transversal(r))
    d = a.maps.copy()
    d.subtract(b.maps)
    assert d and d == difference(r) and a.jumps == b.jumps
    assert a.counts() == b.counts()
    assert a.pooled(True) == b.pooled(True)
    witness = sum(1 << i for i in range(3, 2 * r, 2))
    assert closure(a, witness) == 1 and closure(b, witness) == 2
    assert any(joint(d, tuple(bits(witness))).values())
    if full:
        for s in combinations(range(1, 2 * r + 1), r - 2):
            assert not any(joint(d, s).values())
    # Later, parallel copies make the unordered matroids distinguishable.
    # The union of classes of size two has one of two different ranks.
    duplicate_ranks = []
    for swap in (False, True):
        rows = cycle(r, swap, True)
        doubled = [x for x in set(rows) if rows.count(x) == 2]
        assert len(doubled) == r
        duplicate_ranks.append(Model(doubled).rank)
    assert duplicate_ranks == [r - 1, r]
    print(
        "rank",
        r,
        "labels",
        a.n,
        "sheets",
        a.maps.total(),
        "indices",
        a.counts(),
        "first separating size",
        r - 1,
        "checked all smaller marginals",
        full,
    )


if __name__ == "__main__":
    for r in range(3, 7):
        run(r)
