"""One bit on each projection and one additional generic outcome.

Tests direct signed counts for all masks. The output of the recovery
routines never uses numerical critical point approximations.
"""

from __future__ import annotations

from itertools import combinations
from random import Random

from placed import bits
from reciprocal import subsets
from sympy import Matrix


def values(r, t):
    return [
        sum(
            (-1) ** (r[s] + b.bit_count()) * t ** r[b] * (t - 1) ** (r[s] - r[b])
            for b in subsets(s)
        )
        for s in range(len(r))
    ]


def passed(count, t):
    return count == 1 if t == 1 else (count - 1) % (t * t) == 0


def lift(r):
    return list(r) + [min(k + 1, r[-1]) for k in r]


def independent_from_bits(data):
    return [all(data[b] for b in subsets(s)) for s in range(len(data))]


def recover_from_bits(data):
    indep = independent_from_bits(data)
    return [
        max(b.bit_count() for b in subsets(s) if indep[b]) for s in range(len(data))
    ]


def bases_with_anchor(data):
    n = len(data) // 2
    crossing = {i for i in range(n) if data[i] and not data[i + n]}
    return {s for s in crossing if all((s & t) != t for t in crossing if t != s)}


def big_circuits(data):
    # Passing a modular test is not monotone. Test every proper subset.
    hereditary = independent_from_bits(data)
    return {
        s
        for s, ok in enumerate(data)
        if not ok
        and s.bit_count() >= 3
        and all(hereditary[s ^ (1 << i)] for i in bits(s))
    }


def pairs_reconstructed(n, circuits):
    v = [i for i in range(n) if any(s & (1 << i) for s in circuits)]
    pairs = set()
    for i, j in combinations(v, 2):
        x, y = 1 << i, 1 << j
        if not any((s & x) and (s & y) for s in circuits) and any(
            (s & x) and ((s ^ x ^ y) in circuits) for s in circuits
        ):
            pairs.add((i, j))
    return v, pairs


def classes(r, s):
    return sum(
        1
        for i in bits(s)
        if all(j >= i or r[(1 << i) | (1 << j)] == 2 for j in bits(s))
    )


def test(r):
    n = len(r).bit_length() - 1
    assert all(r[1 << i] == 1 for i in range(n)) and r[-1] >= 2
    simple = classes(r, len(r) - 1) == n
    bases = {s for s in range(len(r)) if r[s] == r[-1] == s.bit_count()}
    genuine = {
        s
        for s in range(len(r))
        if s.bit_count() >= 3
        and r[s] < s.bit_count()
        and all(r[s ^ (1 << i)] == s.bit_count() - 1 for i in bits(s))
    }
    for t in (1, 2, 3, 4, 5, n + 1):
        deg = values(r, t)
        obs = [passed(x, t) for x in deg]
        for s, x in enumerate(deg):
            eta = classes(r, s) - r[s]
            assert x >= 1 + t * eta and (x == 1) == (eta == 0)
            assert (x - 1 - t * eta) % (t * t) == 0
            if simple and t > n - r[-1]:
                assert s.bit_count() - ((x - 1) % (t * t)) // t == r[s]
            if t == 2:
                near_rank = (3 * x - 1) // 2
                assert (near_rank % 2 == 1) == obs[s]
        if simple:
            assert recover_from_bits(obs) == r
        big = big_circuits(obs)
        assert big == genuine
        v, pairs = pairs_reconstructed(n, big)
        assert pairs == {
            (i, j) for i, j in combinations(v, 2) if r[(1 << i) | (1 << j)] == 1
        }
        full = values(lift(r), t)
        assert bases_with_anchor([passed(x, t) for x in full]) == bases
        for s, x in enumerate(deg):
            y = full[s + len(r)]
            assert (y > x) == (r[s] == r[-1])
            if t >= 2:
                assert (y - x) % (t * t) == (t if r[s] == r[-1] else 0)
            if t == 2:
                assert (passed(y, t) != passed(x, t)) == (r[s] == r[-1])


def main():
    rng = Random(91821)
    samples = 0
    for n in range(3, 9):
        for d in range(2, min(5, n) + 1):
            for _ in range(2):
                cols = [
                    [1, *[rng.randrange(3) for _ in range(d - 1)]] for _ in range(n)
                ]
                r = [0] + [
                    Matrix([cols[i] for i in bits(s)]).rank() for s in range(1, 1 << n)
                ]
                if r[-1] >= 2:
                    test(r)
                    samples += 1
    # Every uniform consecutive-end count on a direct sum of rank-one
    # classes is 1. A generic extra element exposes the different bases.
    a = [sum(bool(s & c) for c in (1, 14)) for s in range(16)]
    b = [sum(bool(s & c) for c in (3, 12)) for s in range(16)]
    for t in range(1, 7):
        assert values(a, t) == values(b, t) == [1] * 16
        assert values(lift(a), t) != values(lift(b), t)
    for r in (a, b, [min(2, s.bit_count()) for s in range(32)]):
        test(r)
    print(
        "Verified", samples + 3, "tables, including two different invisible partitions"
    )


if __name__ == "__main__":
    main()
