"""Deletion, contraction, binary power changes, and flag identities."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod

from chains import global_rank, graph_rank, schubert, words
from placed import bits
from sympy import QQ, Matrix, Poly, groebner, symbols


def subsets(mask):
    i = mask
    while i:
        yield i
        i = (i - 1) & mask
    yield 0


def degree(ranks, costs):
    """Independent minimum-product subset definition."""
    rank = ranks[-1]
    bases = [1] * len(ranks)
    for s in range(1, len(ranks)):
        bases[s] = min(
            bases[t] * (costs[i] if ranks[t] < ranks[s] else 1)
            for i in bits(s)
            for t in [s ^ (1 << i)]
        )
    return sum((-1) ** (rank + s.bit_count()) * b for s, b in enumerate(bases))


def recurse(ranks, costs):
    """Apply the ordered deletion-contraction rule directly."""
    if not costs:
        return 1
    if any(ranks[1 << i] == 0 for i in range(len(costs))):
        return 0
    d = min(costs)
    j = costs.index(d)
    low = [r for s, r in enumerate(ranks) if not s & (1 << j)]
    high = [r - 1 for s, r in enumerate(ranks) if s & (1 << j)]
    rest = costs[:j] + costs[j + 1 :]
    if low[-1] < ranks[-1]:
        return (d - 1) * recurse(high, rest)
    return recurse(low, rest) + d * recurse(high, rest)


def subset_transform(arr, sign):
    """In-place Boolean zeta (+1) or Möbius (-1) transform."""
    step = 1
    while step < len(arr):
        for i in range(0, len(arr), 2 * step):
            for j in range(i, i + step):
                arr[j + step] += sign * arr[j]
        step *= 2


def binary_table(ranks, low=2, high=3):
    """All D(A) with low on A, high on its complement, in O(n*2^n)."""
    rank = ranks[-1]
    f = [low**r * high ** (rank - r) for r in ranks]
    g = [(-1) ** (rank + s.bit_count()) * high**r for s, r in enumerate(ranks)][::-1]
    # h(A∩S)=sum_{F subset A,S} mob(h)(F). Compute h with a common denominator.
    subset_transform(f, -1)
    subset_transform(g, 1)
    raw = [x * y for x, y in zip(f, reversed(g))]
    den = high**rank
    assert all(x % den == 0 for x in raw)
    out = [x // den for x in raw]
    subset_transform(out, 1)
    return out


def value_direct(ranks, mask, low=2, high=3):
    rank = ranks[-1]
    return sum(
        (-1) ** (rank + s.bit_count())
        * low ** ranks[s & mask]
        * high ** (r - ranks[s & mask])
        for s, r in enumerate(ranks)
    )


def flats_of(ranks):
    allmask = len(ranks) - 1
    return {
        mask
        for mask, r in enumerate(ranks)
        if all(r < ranks[mask | (1 << i)] for i in bits(allmask ^ mask))
    }


def recover(values):
    """First find the flats. Then recover the ranks in their inclusion order."""
    mob = list(values)
    subset_transform(mob, -1)
    flats = [s for s, u in enumerate(mob) if u]
    assert flats[0] == 0 and flats[-1] == len(mob) - 1
    rank = {0: 0}
    for f in flats[1:]:
        rank[f] = 1 + max(r for s, r in rank.items() if f & s == s)
    return [min(rank[f] for f in flats if f & s == s) for s in range(len(values))]


def solve_system(matrix, powers, sample, lower=None, weights=None):
    """A direct computation on the reciprocal torus, independent of the count."""
    n = len(powers)
    lower = lower or [1] * n
    weights = weights or [1] * n
    v = Matrix(matrix)
    x = symbols("x:" + str(n))
    inv = symbols("inv")
    residual = Matrix(
        [
            s * t**d - c * t**e
            for s, t, d, c, e in zip(sample, x, powers, weights, lower)
        ]
    )
    eq = list(v * residual)
    for normal in v.nullspace():
        active = [i for i in range(n) if normal[i]]
        eq.append(sum(normal[i] * prod(x[j] for j in active if j != i) for i in active))
    eq.append(inv * prod(x) - 1)
    gb = groebner(eq, inv, *x, order="grevlex", domain=QQ, method="f5b")
    assert gb.is_zero_dimensional
    lex = gb.fglm("lex")
    assert len(lex) == n + 1
    # The separating coordinate is the last x. Every other variable
    # is its polynomial, and the eliminant is square-free.
    for var, p in zip((inv, *x[:-1]), list(lex)[:-1]):
        assert (p - var).free_symbols <= {x[-1]}
    q = Poly(lex[-1], x[-1], domain=QQ)
    assert q.is_sqf and all(lex.reduce(g)[1] == 0 for g in eq)
    return q.degree()


def check_systems():
    plane = [[1, 0, 1], [0, 1, 1]]
    for exponents, s, expected in [
        ((2, 2, 2), (2, 5, 7), 3),
        ((2, 3, 3), (2, 5, 7), 8),
        ((2, 3, 5), (2, 5, 7), 16),
        ((1, 2, 3), (13, 31, 57), 4),
        ((1, 2, 3), (3, 7, 17), 3),
        ((1, 2, 3), (2, 5, 7), 1),
    ]:
        actual = solve_system(plane, exponents, s)
        generic = degree(schubert("110"), exponents)
        assert actual == expected
        assert generic == (4 if exponents[0] == 1 else expected)
        print("Three forms", exponents, s, "generic", generic, "actual", actual)
    for word, mat, expected in [
        ("1100", [[1, 0, 1, 1], [0, 1, 1, 2]], 10),
        ("1110", [[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]], 14),
    ]:
        assert solve_system(mat, (2, 2, 2, 3), (2, 3, 5, 7)) == expected
        assert degree(schubert(word), [2, 2, 2, 3]) == expected
    print("Four forms of ranks two and three, exact lengths 10 and 14")


def restricted(ranks, chosen):
    return [
        ranks[sum(1 << chosen[i] for i in bits(s))] for s in range(1 << len(chosen))
    ]


def chain_identity(ranks, n, levels, x, z):
    """Compare the two sides of Theorem C, without sharing a degree routine."""
    k = len(levels)
    left = right = 0
    for coloring in product(range(k + 1), repeat=n):
        chosen = [i for i, c in enumerate(coloring) if c]
        rr = restricted(ranks, chosen)
        d = [levels[coloring[i] - 1] for i in chosen]
        left += (
            z ** (n - len(chosen))
            * (-1) ** rr[-1]
            * prod(x[coloring[i] - 1] for i in chosen)
            * recurse(rr, d)
        )
        r0 = s0 = 0
        term = 1
        for j in range(1, k + 1):
            a = sum(1 << i for i, c in enumerate(coloring) if 0 < c <= j)
            term *= (-x[j - 1]) ** (a.bit_count() - s0) * levels[j - 1] ** (
                ranks[a] - r0
            )
            r0, s0 = ranks[a], a.bit_count()
        right += term * (z + sum(x)) ** (n - s0)
    assert left == right


def rank_word_transform(ranks, n):
    """Convert actual leading coefficients to permutation rank-word counts."""
    rank = ranks[-1]
    coeffs = Counter()
    for order in permutations(range(n)):
        for s, r in enumerate(ranks):
            if r != rank:
                continue
            subset = 0
            positions = []
            for j, i in enumerate(order):
                if s & (1 << i):
                    nxt = subset | (1 << i)
                    if ranks[nxt] > ranks[subset]:
                        positions.append(j)
                    subset = nxt
            coeffs[tuple(positions)] += (-1) ** (rank + s.bit_count())
    assert min(coeffs.values()) >= 0
    # y_i=t_i+...+t_r. Recover t_0,...,t_{r-1} of the first substitution.
    # t'_0 = t_1+...+t_r, t'_j = -t_j for 1 <= j < r.
    guess = Counter()
    for pos, count in (+coeffs).items():
        assert pos[-1] == n - 1
        gaps = [b - a - 1 for a, b in zip((-1, *pos), pos)]
        normalized = Fraction(count, prod(factorial(g) for g in gaps))
        for choices in product(range(rank), repeat=gaps[0]):
            new = [*gaps[1:], 0]
            for j in choices:
                new[j] += 1
            word = "".join("1" + "0" * k for k in new)
            guess[word] += (
                normalized * (-1) ** sum(gaps[1:]) * prod(factorial(k) for k in new)
            )
    assert guess == words(ranks)


def small_checks():
    loop = schubert("0110")
    assert binary_table(loop) == [0] * 16
    assert degree(loop, [2, 3, 5, 7]) == recurse(loop, [2, 3, 5, 7]) == 0
    u = schubert("110")
    assert binary_table(u) == [10, 8, 8, 6, 8, 6, 6, 3]
    failure = binary_table(u, 2, 4)
    subset_transform(failure, -1)
    assert failure[-1] == 0
    examples = [
        schubert(w) for w in ("1", "10", "111", "110", "1101", "10110", "110101")
    ]
    examples.append(graph_rank([(i, j) for j in range(4) for i in range(j)], 4))
    for ranks in examples:
        n = (len(ranks) - 1).bit_length()
        values = binary_table(ranks)
        assert all(value_direct(ranks, i) == v for i, v in enumerate(values))
        assert recover(values) == ranks
        for costs in product((1, 2, 3), repeat=n):
            assert degree(ranks, costs) == recurse(ranks, costs)
        for levels, x, z in [
            ([2], [3], 1),
            ([2, 5], [3, -1], 7),
            ([1, 2, 4], [1, 2, 3], 0),
        ]:
            chain_identity(ranks, n, levels, x, z)
        rank_word_transform(ranks, n)
    print(
        "Ordered recursion, inverse support, chain and rank-word substitutions passed"
    )


def extreme_binary():
    totals = []
    for sign in (True, False):
        ranks = global_rank(2, sign)
        values = binary_table(ranks)
        assert values[0] == value_direct(ranks, 0)
        assert values[-1] == value_direct(ranks, 2**18 - 1)
        assert values[31415] == value_direct(ranks, 31415)
        mob = list(values)
        subset_transform(mob, -1)
        assert {i for i, v in enumerate(mob) if v} == flats_of(ranks)
        totals.append(sum(values))
        print(
            "18 labels",
            "+" if sign else "-",
            "uniform powers 2,3",
            values[-1],
            values[0],
            "binary sum",
            totals[-1],
            "distinct values",
            len(set(values)),
        )
    assert totals[0] - totals[1] == 65536
    print("Mean difference", Fraction(totals[0] - totals[1], 2**18))


def main():
    check_systems()
    small_checks()
    extreme_binary()


if __name__ == "__main__":
    main()
