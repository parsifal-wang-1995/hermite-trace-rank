"""Reproduce the examples and moment separations in "Real roots and random signs"."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial


def dot(u, s):
    return (u & s).bit_count() & 1


def bit_indices(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask -= v


def observation(s, i):
    return 2 * ((s >> ((i - 1) % 5)) & 1) + ((s >> ((i + 1) % 5)) & 1)


def cycle():
    # Truth table j for observer i accepts this mask of parents.
    def success(i, j):
        return sum(
            1 << s for s in range(32) if (j >> observation(s, i)) & 1 == (s >> i) & 1
        )

    good = [[success(i, j) for j in range(16)] for i in range(5)]
    full = 2**32 - 1
    nor = full
    for i in range(5):
        nor &= good[i][1]
        for s in range(32):
            p, q = ((-1) ** ((s >> j) & 1) for j in ((i - 1) % 5, (i + 1) % 5))
            value = 1 - p - q - p * q
            assert abs(value) == 2
            assert (value < 0) == (observation(s, i) == 0)
    assert list(bit_indices(nor)) == [5, 9, 10, 18, 20]
    counts = Counter(
        (a & b & c & d & e).bit_count() for a, b, c, d, e in product(*good)
    )
    assert sum(counts.values()) == 2**20
    assert [counts[i] for i in range(6)] == [300872, 487168, 223024, 34720, 2760, 32]
    # An affine table has an even number of ones on a two-bit input.
    affine = [
        [mask for j, mask in enumerate(row) if j.bit_count() % 2 == 0] for row in good
    ]
    assert (
        max((a & b & c & d & e).bit_count() for a, b, c, d, e in product(*affine)) == 4
    )
    # A second calculation uses compatible subsets, never whole tables.
    need = [[1 << (4 * i + observation(s, i)) for i in range(5)] for s in range(32)]
    address = [sum(row) for row in need]
    conflict = [
        sum(
            1 << t
            for t in range(32)
            if any(need[s][i] == need[t][i] and (s ^ t) & (1 << i) for i in range(5))
        )
        for s in range(32)
    ]
    moments = Counter()

    def visit(rest, addresses, j):
        moments[j] += 1 << (20 - addresses.bit_count())
        while rest:
            mask = rest & -rest
            i = mask.bit_length() - 1
            rest ^= mask
            visit(rest & ~conflict[i], addresses | address[i], j + 1)

    visit(full, 0, 0)
    assert max(moments) == 5
    for k in range(6):
        assert moments[k] == sum(c * comb(j, k) for j, c in counts.items())
        assert counts[k] == sum(
            (-1) ** (j - k) * comb(j, k) * c for j, c in moments.items() if j >= k
        )
    print(
        "Five-cycle. Tables",
        sorted(counts.items()),
        "binomial sums",
        sorted(moments.items()),
    )


def independent_polynomial(d, colors):
    """Exact independent set polynomial of the translation graph by deletion."""
    edges = [sum(1 << (i ^ v) for v in set(colors)) for i in range(1 << d)]

    @cache
    def count(S):
        if not S:
            return (1,)
        i = max(bit_indices(S), key=lambda v: (edges[v] & S).bit_count())
        rest = S ^ (1 << i)
        yes = (0, *count(rest & ~edges[i]))
        no = count(rest)
        a = [0] * max(len(yes), len(no))
        for coeffs in (yes, no):
            for j, n in enumerate(coeffs):
                a[j] += n
        return tuple(a)

    return count((1 << (1 << d)) - 1)


def order_profile(d, colors, k):
    """Anonymous edge counts, equivalently joint projection degrees."""
    occupied = {v: i for i, v in enumerate(colors)}

    def key(A):
        e = [0] * len(colors)
        for u, v in combinations(A, 2):
            if u ^ v in occupied:
                e[occupied[u ^ v]] += 1
        return tuple(e)

    return Counter(key(A) for A in combinations(range(1 << d), k))


def circuit_gap(m):
    cube = [1 << i for i in range(m)]
    folded = [*cube[:-1], (1 << (m - 1)) - 1]
    B = independent_polynomial(m, cube)
    C = independent_polynomial(m, folded)
    assert B[:m] == C[:m]
    gap = (C + (0,) * m)[m] - B[m]
    assert gap == (-1) ** m * 2 ** (m - 1) * factorial(m - 1)
    if m <= 5:
        for j in range(1, m):
            assert order_profile(m, cube, j) == order_profile(m, folded, j)
    block = 2**m
    load = lambda rate: (len(rate) - 1) * block
    assert load(B) == block**2 // 2
    assert load(C) == block * (block // 2 - (m % 2) * comb(m - 1, m // 2))
    # Fine patching asks for a linear space avoiding all directions.
    assert any(all(dot(w, v) for v in folded) for w in range(block)) == (m % 2 == 0)
    assert any(
        all(dot(w, v) or dot(z, v) for v in folded)
        for w, z in product(range(block), repeat=2)
    )
    print(
        f"m={m}. First gap at order {m} is {factorial(m) * gap}. Maxima {load(B)} versus {load(C)}."
    )


def projection_census():
    # All 3-element simple vector families in the three-bit space.
    for B in combinations(range(1, 8), 3):
        data = [order_profile(3, B, k) for k in (1, 2, 3)]
        dependent = (B[0] ^ B[1] ^ B[2]) == 0
        assert any(all(key) for key in data[2]) == dependent
        for J in ((), (0,), (1, 2), (0, 1, 2)):
            P = independent_polynomial(3, [B[j] for j in J])
            for k in (1, 2, 3):
                assert (
                    sum(
                        c
                        for key, c in data[k - 1].items()
                        if all(key[i] == 0 for i in J)
                    )
                    == (P + (0,) * 3)[k]
                )


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    cycle()
    projection_census()
    for m in range(3, 6):
        circuit_gap(m)


if __name__ == "__main__":
    main()
