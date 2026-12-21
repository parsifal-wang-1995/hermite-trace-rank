"""The real Morse polynomial and the inverse from one ordered sample.

Finite computations on rational row configurations. A bit mask names a
subset, and a leader map records which sample order occurs in each
coordinate. The geometric proof is in the accompanying manuscript.
"""

from __future__ import annotations

from collections import Counter
from functools import cache
from itertools import combinations
from math import prod
from random import Random

from five_points import CONFIGS
from sympy import Matrix


def bits(s):
    while s:
        l = s & -s
        yield l.bit_length() - 1
        s ^= l


def subsets(s):
    j = s
    while True:
        yield j
        if not j:
            return
        j = (j - 1) & s


def sign(k):
    return -1 if k % 2 else 1


def rank_table(rows):
    """Incremental elimination, with rationally equivalent integer rows."""
    n = len(rows)
    basis = [()] * (1 << n)
    for s in range(1, 1 << n):
        i = next(bits(s))
        old = basis[s ^ (1 << i)]
        v = rows[i]
        for j, w in old:
            if v[j]:
                v = tuple(w[j] * a - v[j] * b for a, b in zip(v, w))
        fresh = next((j for j, x in enumerate(v) if x), None)
        basis[s] = old if fresh is None else (*old, (fresh, v))
    return tuple(len(b) for b in basis)


def sample_weights(n):
    # Digits in [0,B), added in pairs without carry in the linear position.
    base = 1 + n + 2 * n**3
    return [base + i + 2 * n * i * i for i in range(n)]


class Model:
    def __init__(self, rows):
        assert rows and all(any(row) and len(row) == len(rows[0]) for row in rows)
        self.rows = rows
        self.n = len(rows)
        self.whole = (1 << self.n) - 1
        r = self.r = rank_table(rows)
        self.rank = r[-1]

        @cache
        def beta(u, f):
            assert f != u and f & u == f
            x = sum(
                sign(r[u] - r[f] + b.bit_count()) * r[f | b] for b in subsets(u ^ f)
            )
            assert x >= 0
            if x:
                assert all(r[f | (1 << j)] > r[f] for j in bits(u ^ f))
                if r[u] == r[f] + 1:
                    assert x == 1
            return x

        self.beta = beta

        @cache
        def visit(u):
            if u == 0:
                return [((), 1)]
            out = []
            for f in subsets(u ^ (u & -u)):
                if b := beta(u, f):
                    out.extend((((u, f), *path), b * c) for path, c in visit(f))
            return out

        self.flags = visit(self.whole)
        self.maps = Counter()
        self.jumps = Counter()
        self.indices = Counter()
        for path, c in self.flags:
            leaders = [0] * self.n
            jumps = [0] * self.n
            for u, f in path:
                leader = next(bits(u))
                jumps[leader] = r[u] - r[f]
                for i in bits(u ^ f):
                    leaders[i] = leader
            assert all(v <= i for i, v in enumerate(leaders))
            assert len(set(leaders)) == len(path)
            self.maps[tuple(leaders)] += c
            self.jumps[tuple(jumps)] += c
            self.indices[self.rank - len(path)] += c

    def transform(self, x, y):
        r = self.rank
        return sum(
            sign(r + s.bit_count()) * (x + y) ** k * y ** (r - k)
            for s, k in enumerate(self.r)
        )

    def mixed(self, d):
        assert list(d) == sorted(d, reverse=True) and min(d) >= 2
        value = 0
        for s in subsets(self.whole):
            v, selected = 1, 0
            for i in reversed(list(bits(s))):
                k = selected | (1 << i)
                if self.r[k] > self.r[selected]:
                    v *= d[i]
                    selected = k
            value += sign(self.rank + s.bit_count()) * v
        return value

    def verify(self):
        n, r = self.n, self.rank
        for x in range(r + 1):
            y = r + 2 - x
            flag = sum(w * x ** (r - i) * y**i for i, w in self.indices.items())
            assert flag == self.transform(x, y)
        powers = [2 + (n - i) // 2 for i in range(n)]
        assert self.mixed(powers) == sum(
            c * prod(powers[i] - 1 for i in set(p)) for p, c in self.maps.items()
        )
        # The response has no label for the critical point. Each individual
        # polynomial consists of the affine unit and n pair sums.
        w = sample_weights(n)
        pairs = {w[i] + w[j]: (i, j) for i in range(n) for j in range(i + 1)}
        assert len(pairs) == n * (n + 1) // 2 and max(pairs) < 4 * min(w)
        packages = Counter()
        for p, c in self.maps.items():
            packages[tuple(sorted(w[i] + w[j] for i, j in enumerate(p)))] += c
        recovered = Counter()
        for exponents, c in packages.items():
            p = dict(pairs[k] for k in exponents)
            recovered[tuple(p[i] for i in range(n))] += c
        assert recovered == self.maps
        # Every rank can already be maximized on the full chains alone.
        bases = [p for p in recovered if len(set(p)) == r]
        for s, k in enumerate(self.r):
            assert max(len({p[i] for i in bits(s)}) for p in bases) == k
            assert all(len({p[i] for i in bits(s)}) <= k for p in recovered)
        return packages

    def signs(self):
        """Bounded chambers by enumerating the extreme rays of each sign cone."""
        urows = Matrix(self.rows)
        r = self.r

        @cache
        def rays(u, h):
            # h is a hyperplane of the restriction to u.
            us = tuple(bits(u))
            hs = tuple(bits(h))
            for v in urows[list(hs), :].nullspace():
                a = urows * v
                if any(a[i] for i in us):
                    return sum(1 << i for i in us if a[i] < 0)
            raise ValueError("no ray")

        @cache
        def chambers(u, f):
            leader = u & -u
            block = u ^ f
            supports = []
            for z in subsets(block):
                h = z | f
                if r[u] != r[h] + 1:
                    continue
                outside = u ^ h
                if any(r[h | (1 << i)] == r[h] for i in bits(outside)):
                    continue
                neg = rays(u, h)
                assert not neg & h
                supports.append((outside, neg))
            good = []
            for signs in subsets(block ^ leader):
                seen = 0
                for outside, neg in supports:
                    if (signs & outside) not in (neg, outside ^ neg):
                        continue
                    if not outside & leader:
                        break
                    seen |= outside
                else:
                    if seen == block:
                        good.append(signs)
            assert len(good) == self.beta(u, f)
            return good

        out = Counter()
        for path, c in self.flags:
            signs = [0]
            for u, f in path:
                signs = [a | b for a in signs for b in chambers(u, f)]
            assert len(signs) == c
            for s in signs:
                out[s, self.rank - len(path)] += 1
        return out

    def pooled(self, by_index=False):
        """Pool the orders, retaining the coordinate and optionally the index."""
        out = Counter()
        for p, c in self.maps.items():
            group = self.rank - len(set(p)) if by_index else 0
            for i, j in enumerate(p):
                out[group, i, j] += c
        return out

    def counts(self):
        return tuple(self.indices[i] for i in range(self.rank))


def rows(points):
    return [(1, x, y) for x, y in points]


def matching(swap):
    p = [(0, 0), (1, 1), (2, 1), (4, 1), (1, 2), (1, 4)]
    if swap:
        p[3], p[4] = p[4], p[3]
    p.extend(tuple(3 * x for x in p[j]) for j in (2, 3))
    return rows(p)


def grid_match(swap):
    p = [(1, 2, 4), (0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]
    if swap:
        p[1], p[2] = p[2], p[1]
    for i, c in zip((1, 3, 4), (1, 2, 5)):
        p.append(tuple(x + c * y for x, y in zip(p[0], p[i])))
    return p


def triples(model):
    return [
        tuple(j + 1 for j in bits(s))
        for s, k in enumerate(model.r)
        if s.bit_count() == 3 and k == 2
    ]


def collision(grid):
    sample = grid_match if grid else matching
    a, b = [Model(sample(q)) for q in [False, True]]
    pa, pb = a.verify(), b.verify()
    assert pa != pb and a.r != b.r
    assert (a.jumps == b.jumps) == grid
    assert a.counts() == ((29, 49, 21) if grid else (17, 27, 11))
    for k in range(a.n):
        assert sum(c * t[k] for t, c in a.jumps.items()) == sum(
            c * t[k] for t, c in b.jumps.items()
        )
    assert a.pooled(True) == b.pooled(True) and a.pooled() == b.pooled()
    assert a.indices == b.indices
    per = []
    for m in (a, b):
        lines = triples(m)
        assert len(lines) == (7 if grid else 4)
        ds = Counter(i for t in lines for i in t)
        per.append(max(sum(ds[i] == (3 if grid else 2) for i in t) for t in lines))
        print(sample.__name__, lines, "indices", m.counts(), "sheets", m.maps.total())
    assert per == [3, 2]
    print(
        "Equal pooled orders even per index. Grouped Hessian orders equal?",
        grid,
        "Grouped covariance orders equal?",
        pa == pb,
    )


def suite():
    rng = Random(23470)
    examples = 0
    for n in range(2, 9):
        for dim in range(1, min(n, 5) + 1):
            for _ in range(2):
                m = Model(
                    [
                        (1, *[rng.randrange(-2, 3) for _ in range(dim - 1)])
                        for _ in range(n)
                    ]
                )
                m.verify()
                examples += 1
    # A disconnected example and a graphic example, including a parallel pair.
    m = Model(
        [
            (1, 0, 0, 0),
            (0, 1, 0, 0),
            (1, 1, 0, 0),
            (0, 0, 1, 0),
            (0, 0, 0, 1),
            (0, 0, 1, 1),
        ]
    )
    m.verify()
    assert m.signs().total() == m.maps.total()
    u = [
        tuple(int(i == k) - int(j == k) for k in range(4))
        for i, j in combinations(range(4), 2)
    ]
    m = Model(u + [u[0]])
    m.verify()
    assert m.signs().total() == m.maps.total()
    print(
        "Checked full rank recovery, the homogeneous transform and unequal degrees on",
        examples + 2,
        "additional configurations.",
    )


if __name__ == "__main__":
    for name, points in CONFIGS.items():
        m = Model(rows(points))
        m.verify()
        signs = m.signs()
        positive = tuple(signs[0, i] for i in range(m.rank))
        print(
            name,
            m.counts(),
            "positive",
            positive,
            "ML, covariance, distance",
            tuple(m.transform(1, t) for t in range(3)),
        )
    collision(False)
    collision(True)
    suite()
