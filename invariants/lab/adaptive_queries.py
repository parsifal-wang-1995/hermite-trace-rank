"""Adaptive h+1 queries, within two of the general lower bound.

A centered reference and three initial sets locate all deficits and
their total. From then on the candidates are linearly ordered by prefix
sums. A median comparison halves the number of surviving vectors.
"""

from fractions import Fraction as F
from random import Random

from odd_queries import (
    cluster_order,
    feasible,
    isolated_table,
    reference,
    report,
    triples,
)
from placed import bits, mask_of


def next_partition(n, w, z):
    """Return a reference having only short possible support sets."""
    h = n // 2
    E = (1 << n) - 1
    z = list(z)
    size = n
    for _ in range(n):
        order, family = cluster_order(n, w, z, with_family=True)
        # For a strictly largest pair in a triple either both must
        # change or neither. Other conditions are enforced by family.
        pairs = []
        for t, m in w.items():
            a = sorted(t, key=lambda i: z[i] - m[i])
            if z[a[0]] - m[a[0]] < z[a[1]] - m[a[1]]:
                pairs.append((a[1], a[2]))
        possible = sorted(
            s
            for s in family
            if s != E and all(((s >> a) ^ (s >> b)) & 1 == 0 for a, b in pairs)
        )
        seen = 0
        for s in possible:
            assert s & seen == 0
            seen |= s
        large = [s for s in possible if s.bit_count() > h]
        if not large:
            return z, order, possible + [1 << i for i in bits(E ^ seen)]
        (S,) = large
        assert S.bit_count() < size
        size = S.bit_count()
        gaps = []
        for t, m in w.items():
            inside = [j for j in t if S >> j & 1]
            if len(inside) != 2:
                continue
            i = inside[0]
            k = next(j for j in t if not S >> j & 1)
            gaps.append(z[i] - m[i] - z[k] + m[k])
        step = min(gaps)
        assert step > 0
        for i in bits(S):
            z[i] -= step
        assert feasible(w, z)
    raise ArithmeticError("centering did not terminate")


def packet_sets(n, groups):
    """Merge to exactly three parts, none larger than h."""
    h = n // 2
    groups = list(groups)
    while len(groups) > 3:
        groups.sort(key=int.bit_count)
        assert (groups[0] | groups[1]).bit_count() <= h
        groups = [groups[0] | groups[1], *groups[2:]]
    assert len(groups) == 3 and max(a.bit_count() for a in groups) <= h
    for i, g in enumerate(groups):
        extra = h + 1 - g.bit_count()
        yield g | mask_of(list(bits(groups[(i + 2) % 3]))[:extra])


def fill(caps, D):
    """Solve t + sum min(t,c_i) = D exactly, all caps nonnegative."""
    left = D
    ordered = sorted(caps)
    for count, x in enumerate(ordered):
        size = len(caps) + 1 - count
        if size * x >= left:
            return F(left, size)
        left -= x
    return F(left)


def candidates(w, z, c, D, order, K):
    """At most one candidate per possible index of a largest deficit."""
    j = next(a for a in order if not K >> a & 1)
    solutions = set()
    for i in bits(K):
        caps = {}
        for k in bits(K ^ (1 << i)):
            m = w[tuple(sorted((i, j, k)))]
            caps[k] = z[k] - m[k] - z[j] + m[j]
        if min(caps.values()) < 0:
            continue
        t = fill(list(caps.values()), D)
        d = [0] * len(z)
        d[i] = t
        for k, h in caps.items():
            d[k] = min(h, t)
        assert sum(d) == D
        b = tuple(zl + c - dl for zl, dl in zip(z, d))
        if feasible(w, b):
            solutions.add(tuple(d))
    # Cut at a known zero before arranging K. Every strictly positive
    # or strictly negative set of a difference is now a linear interval.
    start = order.index(j)
    inside = [i for i in order[start:] + order[:start] if K >> i & 1]
    return sorted(solutions, key=lambda d: tuple(d[i] for i in inside)), inside


def setup(n, lower):
    w = triples(n, lower)
    return setup_given(n, w)


def setup_given(n, w):
    z, order, groups = next_partition(n, w, reference(n, w))
    first = list(packet_sets(n, groups))
    return w, z, order, first


def solve(plan, query):
    """query(s) gives the signed sum of the unknown charges on mask s."""
    w, z, order, initial = plan
    n = len(z)
    h = n // 2
    E = (1 << n) - 1
    raw = {}

    def read(s):
        assert s.bit_count() == h + 1
        if s not in raw:
            raw[s] = query(s)
        return raw[s] - report(s, z)

    for s in initial:
        read(s)
    K = min(initial, key=read)
    c = F(max(map(read, initial)) + read(K), 2)
    D = c - read(K)
    if not D:
        b = tuple(x + c for x in z)
    else:
        pool, inside = candidates(w, z, c, D, order, K)
        padding = list(bits(E ^ K))
        while len(pool) > 1:
            j = len(pool) // 2
            L, R = pool[j - 1 : j + 1]
            k = next(k for k, i in enumerate(inside) if L[i] != R[i])
            s = mask_of([*inside[: k + 1], *padding[: h - k]])
            values = [sum(d[i] for i in bits(s)) for d in pool]
            assert values == sorted(values) and values[j - 1] < values[j]
            measured = F(c + D - read(s), 2)
            keep = [d for d, v in zip(pool, values) if v == measured]
            assert len(keep) <= (len(pool) + 1) // 2
            pool = keep
        if not pool:
            raise ValueError("inconsistent charge data")
        b = tuple(u + c - v for u, v in zip(z, pool[0]))
    if not feasible(w, b) or any(report(s, b) != r for s, r in raw.items()):
        raise ValueError("inconsistent reports")
    assert len(raw) <= 3 + h.bit_length()
    return b, list(raw)


def reconstruct(n, lower, query):
    E = (1 << n) - 1
    b, queries = solve(setup(n, lower), lambda s: 2 * (query(s) - lower(E ^ s)))
    if any(x.denominator != 1 or x < 0 for x in b) or sum(b) % 2:
        raise ValueError("non-integral conductor data")
    return list(map(int, b)), queries


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    from odd_queries import checks_tree

    rng = Random(1222)
    for n in (3, 5, 7, 9, 17, 33):
        h = n // 2

        def lower(s, h=h):
            assert s.bit_count() <= h
            return 3 * s.bit_count() * (s.bit_count() - 1) // 2

        plan = setup(n, lower)
        E = (1 << n) - 1
        count = []
        for j in range(n):
            d = isolated_table(n, j)
            b, extra = solve(
                plan, lambda s, d=d, E=E, lower=lower: 2 * (d(s) - lower(E ^ s))
            )
            assert list(b) == [6 * h - 3 - int(i == j) for i in range(n)]
            count.append(len(extra))
        print(
            f"{n} sheets, {min(count)} to {max(count)} queries, upper bound {3 + h.bit_length()}."
        )
    total = sum(
        checks_tree(n, rng, (setup_given, solve))
        for n in (3, 5, 7, 9, 11, 17)
        for _ in range(3)
    )
    print(f"Decoded {total} exact tree data sets adaptively.")


if __name__ == "__main__":
    main()
