"""When does a single joint reading determine two labelled plane branches?

All arithmetic is exact. Work after the separation level detected by
the common-prefix routine. This script implements the two constructive
decoders, checks the odd and parity arguments on finite families, and
constructs actual ambiguous Puiseux pairs for every exceptional type.
"""

from collections import Counter
from itertools import combinations
from math import gcd, lcm
from random import Random

from plane_pairs import (
    all_contacts,
    common_prefix,
    difference,
    greedy,
    hist_subtract,
    merge,
    read,
    sample,
    unpack,
)


def two_part(n):
    """Largest power of two dividing n>0."""
    return n & -n


def exceptional(e, f):
    return e == f and e > 1 or two_part(e) == two_part(f) > 1


def peel_odd(n, m, c, total):
    """n>m, n odd. The other branch can occupy only H."""
    step = c // m
    visible = {x for x in total if x % step}
    first = min(visible)
    current = sorted(x - first for x in visible if first <= x < 2 * first)
    assert current[0] == 0
    while len(current) < n:
        rest = visible - set(current)
        y = min(rest)
        b = y
        if (
            y - first > current[-1]
            and (y - first) % step == 0
            and 2 * y - first in visible
        ):
            b = y - first
        k = len(current)
        q = c // gcd(c, k * b)
        assert q >= 3 and n % (k * q) == 0
        current = [j * b + x for j in range(q) for x in current]
    right = hist_subtract(total, current)
    assert len(right) == m
    return current, right


def two_adic(n, m, c, total):
    """Separate the distinct symmetry centers, then solve by reflection."""
    assert two_part(n) != two_part(m)
    D = max(total)
    # If a branch has the larger 2-part, its top exponent has a prescribed 2-part.
    big = max(two_part(n), two_part(m))
    owns_top = two_part(D) == two_part(c) // big
    if (two_part(n) == big) != owns_top:
        b, a = two_adic(m, n, c, total)
        return a, b
    d, rem = divmod(2 * sum(total) - n * D, m)
    assert rem == 0 and 0 <= d < D
    union = Counter(total)
    a = Counter()
    for x in sorted(union, reverse=True):
        a[x] = union[x] - union[d - x] + a[x + D - d]
        assert 0 <= a[x] <= union[x]
    A = sorted(a.elements())
    B = hist_subtract(total, A)
    assert len(A) == n and len(B) == m
    return A, B


def split_compressed(n, m, c, total):
    if n < m:
        B, A = split_compressed(m, n, c, total)
        return A, B
    if n == m == 1:
        return [0], [0]
    if two_part(n) != two_part(m):
        return two_adic(n, m, c, total)
    if n > m and n % 2:
        return peel_odd(n, m, c, total)
    raise ValueError("a universal two-branch inverse is impossible on these sizes")


def single_pair(e, f, reading):
    """One pair suffices on the universally identifiable sizes."""
    if exceptional(e, f):
        raise ValueError("use one additional singleton on this class")
    L = lcm(e, f)
    alpha = unpack(reading, e + f)
    T, gamma, events = common_prefix(alpha, L)
    residual = difference(alpha, gamma)
    g, _ = events[-1]
    r = lcm(g, L // gcd(L, T))
    hist = Counter(residual)
    if hist[0] != 2 * r:
        assert r != g and hist[0] == g + r
        profile = []
        for k in (g, r):
            block = [
                x for x, h in sorted(hist.items()) if h in (k, g + r) for _ in range(k)
            ]
            profile.append(block)
        if len(profile[0]) == f:
            profile.reverse()
        A, B = profile
    else:
        assert all(v % r == 0 for v in hist.values())
        P, Q = split_compressed(e // r, f // r, L // r, residual[::r])
        A, B = ([x for x in row for _ in range(r)] for row in (P, Q))
    assert len(A) == e and len(B) == f and merge(A, B) == residual
    return [a + b for a, b in zip(A, gamma)], [a + b for a, b in zip(B, gamma)]


def profiles(n, bound):
    """All cyclic profiles of size n with last jump at most bound*n."""

    def rec(M, previous, profile):
        if M == n:
            yield tuple(profile)
            return
        for t in range(previous + 1, bound * n + 1):
            q = n // gcd(n, M * t)
            if q == 1:
                continue
            yield from rec(
                M * q, t, [a + (t - previous) * (i // M) for i, a in enumerate(profile)]
            )

    yield from rec(1, 0, [0] * n)


def exhaustive(bound=3, max_size=10):
    history = {n: list(profiles(n, bound)) for n in range(1, max_size + 1)}
    pairs = 0
    for m, n in combinations(history, 2):
        c = lcm(n, m)
        seen = {}
        examples = 0
        for u in history[n]:
            A = [t * (c // n) for t in u]
            for v in history[m]:
                B = [t * (c // m) for t in v]
                total = sorted(A + B)
                if exceptional(m, n):
                    key = tuple(total)
                    if key in seen:
                        examples += 1
                    seen[key] = (u, v)
                else:
                    assert split_compressed(n, m, c, total) == (A, B)
                pairs += 1
        assert bool(examples) == exceptional(m, n)
    return pairs


def ambiguous(e, f):
    """Two systems with orbit lengths e and f and equal joint profile."""
    assert exceptional(e, f)
    if e == f:
        first = {e: (1, 0), e + 1: (1, 0)}
        second = {e: (2, 0), 2 * e + 1: (1, 0)}
        return [first, second], [second, first]
    r = gcd(e, f) // 2
    p, q = e // (2 * r), f // (2 * r)
    L = lcm(e, f)
    c = L // r
    t = 2 * L
    W = 5 * p * q

    def branch(s, index, option):
        data = {t: (index, 0)}
        if r > 1:
            data[L + c] = (1, 0)
        jump = c // s
        if s > 1:
            data[t + jump] = (1, 0)
        data[t + W + (option - (s - 1)) * jump] = (1, 0)
        return data

    return [[branch(p, 1, eps), branch(q, 2, 1 - eps)] for eps in (0, 1)]


def indices(e, f, rows):
    profile = all_contacts(rows, [e, f])
    A = [(0, i) for i in range(e)]
    B = [(1, j) for j in range(f)]
    return greedy(A, profile), greedy(B, profile), greedy(A + B, profile)


def check_expansions(bound=18):
    rng = Random(92131)
    ambiguities = unique = 0
    for e in range(1, bound + 1):
        for f in range(1, e + 1):
            if exceptional(e, f):
                first, second = ambiguous(e, f)
                a, b, joint = indices(e, f, first)
                x, y, same = indices(e, f, second)
                assert (a, b) != (x, y) and joint == same
                ambiguities += 1
            else:
                for _ in range(3):
                    a, b, t = indices(e, f, sample([e, f], rng))
                    assert single_pair(e, f, read(t)) == (a, b)
                    unique += 1
    return unique, ambiguities


def six_and_two():
    tables = []
    for r, s in ((5, 15), (7, 9)):
        rows = [{6: (1, 0), 8: (1, 0), 6 + r: (1, 0)}, {6: (2, 0), 6 + s: (1, 0)}]
        tables.append(indices(6, 2, rows))
    assert tables == [
        ([0, 8, 16, 27, 35, 43], [0, 21], [0, 6, 14, 22, 33, 41, 49, 57]),
        ([0, 8, 16, 29, 37, 45], [0, 15], [0, 6, 14, 22, 33, 41, 49, 57]),
    ]


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    six_and_two()
    print(exhaustive(), "compressed profile pairs checked exhaustively.")
    a, b = check_expansions()
    print(
        f"Recovered {a} Puiseux inputs and verified {b} ambiguous size pairs through 18."
    )


if __name__ == "__main__":
    main()
