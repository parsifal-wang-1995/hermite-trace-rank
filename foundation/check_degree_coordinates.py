"""Finite enumeration for the optimal coordinate degree and two-factor span."""

from itertools import combinations_with_replacement
from math import comb
from random import Random

from degree_coordinates import (
    bound,
    chart,
    count,
    extremal,
    improve,
    monomial_algebra,
    product_count,
    violation,
)
from flint import nmod_mat

P = 1000000007


def extend(previous):
    k = len(next(iter(next(iter(previous)))))
    new = set()
    for S in previous:
        for a in S:
            for j in range(k):
                b = (*a[:j], a[j] + 1, *a[j + 1 :])
                if b not in S and all(
                    (*b[:i], h - 1, *b[i + 1 :]) in S for i, h in enumerate(b) if h
                ):
                    new.add(S | {b})
    return new


def plane(n):
    d = bound(2, n)
    r = n - count(2, d)
    L = (*extremal(2, d), *((d + 1 - 2 * i, i) for i in range((d + 1) // 2, (d + 1) // 2 - r, -1)))
    assert len(L) == n and violation(L) is None
    c = (d + 2) // 2
    ranks = []
    for j in range(d + 1):
        e = min(j + 1, d - j + 1) + int(c <= j < c + r)
        assert e == sum(sum(a) == j for a in L)
        ranks.append(e + (ranks[-1] if ranks else 0))
    return tuple(ranks)


def test_lengths(k, limit):
    group = {frozenset({(0,) * k})}
    trials = closed = 0
    for n in range(1, limit + 1):
        if n > 1:
            group = extend(group)
        d = bound(k, n)
        test = plane(n) if k == 2 else None
        for S in group:
            trials += 1
            if violation(tuple(S)) is not None:
                continue
            closed += 1
            assert max(map(sum, S)) <= d
            for a in S:
                for j, r in enumerate(a):
                    if r:
                        assert (*a[:j], r - 1, *a[j + 1 :]) in S
            if test is not None:
                assert all(sum(sum(a) <= j for a in S) >= r for j, r in enumerate(test))
    print(
        k,
        "variables",
        trials,
        "lower sets through length",
        limit,
        "including",
        closed,
        "closed under contractions",
    )


def test_algorithm():
    for k, n in [(2, 18), (3, 12), (4, 11), (5, 12)]:
        test = extremal(k, bound(k, n))
        assert len(test) == count(k, bound(k, n))
        assert violation(test) is None
        M, e = monomial_algebra(test)
        assert chart(M, e).degree == bound(k, n)
        S = [(j,) + (0,) * (k - 1) for j in range(n)]
        M, e = monomial_algebra(S)
        course = list(improve(M, e))
        assert course[-1][1].degree <= bound(k, n)
        for j, (operation, proposed) in enumerate(course[1:], 1):
            prev = course[j - 1][1]
            assert (operation[0] == "linear" and prev.ranks == proposed.ranks) or proposed.improves(
                prev
            )
    S = [(i, j) for j in range(3) for i in range((2 - j) * 14 + 1)]
    course = list(improve(*monomial_algebra(S)))
    assert [c.degree for op, c in course] == [28, 14, 14, 8]
    print("Linear and quadratic substitutions verified on thin quotients, including length 45.")


def product_example(k, d):
    S = extremal(k, d)
    n = len(S)
    q = product_count(n)
    assert comb(q, 2) < n <= comb(q + 1, 2) and q >= 2 ** (k + 2) - 1
    index = {a: j for j, a in enumerate(S)}
    terms = [
        [
            (index[x], index[tuple(u - v for u, v in zip(a, x, strict=True))])
            for x in S
            if all(u >= v for u, v in zip(a, x, strict=True))
        ]
        for a in S
    ]
    rng = Random(20261222)
    vectors = [[rng.randrange(P) for _ in S] for _ in range(q)]
    rows = [
        [sum(X[i] * Y[j] for i, j in group) % P for group in terms]
        for X, Y in combinations_with_replacement(vectors, 2)
    ]
    assert nmod_mat(rows, P).rank() == n
    print("Rank", n, "spanned by products of", q, "rows, attaining the dimension bound.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions.")
    for k, n in [(2, 24), (3, 12), (4, 9)]:
        test_lengths(k, n)
    test_algorithm()
    product_example(1, 36)
    product_example(2, 20)
