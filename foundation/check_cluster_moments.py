"""Verify ranks in the 54-sheet example by coinvariants and sparse elimination.

The compressed calculation uses the trace polynomial of degree at most two.
Small inputs are also checked directly, without the character argument.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

from cluster_moments import (
    anchored,
    coefficient,
    difference_family,
    moments,
    next_difference,
    separation,
    small_example,
)
from flint import fmpq
from sympy import Symbol, interpolate


def sparse_rank(columns):
    """Exact rank over Q, with each input column a sparse dictionary."""
    basis = {}
    for column in columns:
        v = {i: fmpq(a) for i, a in column.items() if a}
        while v:
            p = min(v)
            x = v[p]
            if p not in basis:
                basis[p] = {j: b / x for j, b in v.items()}
                break
            for j, b in basis[p].items():
                a = v.get(j, 0) - x * b
                if a:
                    v[j] = a
                else:
                    v.pop(j, None)
    return len(basis)


def pattern(word):
    codes = {}
    return tuple(codes.setdefault(i, len(codes)) for i in word)


def reduce_labels(word, marks):
    """Leave the marked letters alone. Order other labels by first occurrence."""
    seen = [{} for _ in marks]
    return tuple(
        (g, i if i < marks[g] else marks[g] + seen[g].setdefault(i, len(seen[g]))) for g, i in word
    )


@cache
def matrices(k, degree, marks, sizes=None):
    """Columns indexed by orbits of words. Optional sizes disable compression."""
    letters = tuple(
        (g, i) for g, m in enumerate(marks) for i in range(m + k if sizes is None else sizes[g])
    )
    terms = [exp for exp in product(range(3), repeat=k) if sum(exp) <= degree]
    cols = {}
    ids = {}
    for v in product(letters, repeat=k):
        if sizes is None and reduce_labels(v, marks) != v:
            continue
        data = {}
        for exp in terms:
            full = tuple(p for p, d in zip(v, exp, strict=True) if d == 2)
            if sizes is None:
                full = reduce_labels(full, marks)
            partial = tuple(g for (g, _), d in zip(v, exp, strict=True) if d == 1)
            data[ids.setdefault((exp, full, partial), len(ids))] = 1
        cols[v] = data
    return cols


def sampled(S, k, d, marks, swap=False, sizes=None):
    if not S:
        return 0
    cols = matrices(k, d, marks, sizes)
    keep = [w for w in cols if pattern(w) in S]
    if not swap:
        return sparse_rank(cols[w] for w in keep)

    def flip(w):
        return tuple((g, 1 - i) if g == 0 and i < 2 else (g, i) for g, i in w)

    # Trace of the transposition = twice the dimension of invariants minus dimension.
    return 2 * sparse_rank(
        Counter(cols[w]) + Counter(cols[flip(w)]) for w in keep if flip(w) >= w
    ) - sparse_rank(cols[w] for w in keep)


@cache
def character(S, k, d, r):
    def trace(*marks, swap=False):
        return sampled(S, k, d, tuple(marks) + (0,) * (r - len(marks)), swap)

    empty = trace()
    one = trace(1)
    same = trace(2) - 2 * one + empty
    diff = trace(1, 1) - 2 * one + empty
    trans = trace(2, swap=True) - empty
    linear = one - empty - same - (r - 1) * diff
    const = 2 * (empty - r * linear) - r * same - r * (r - 1) * diff - r * trans
    assert const % 2 == 0
    return const // 2, linear, same, diff, trans


def rank(S, k, d, sizes):
    if d == 2 * k:
        n = sum(sizes)
        return sum(factorial(n) // factorial(n - 1 - max(p)) for p in S)
    a, b, c, h, _ = character(S, k, d, len(sizes))
    return (
        a
        + b * sum(sizes)
        + c * sum(x * (x - 1) // 2 for x in sizes)
        + h * sum(x * y for x, y in combinations(sizes, 2))
    )


def unions(k):
    types = sorted({pattern(w) for w in product(range(k), repeat=k)})
    for b in range(1, len(types) + 1):
        yield from combinations(types, b)


def final_kernel(k, m):
    """Line-sum equations on a single cluster with one duplicated letter."""

    def columns():
        for j in range(1, k):
            for i in range(j):
                for p in permutations(range(m), k - 1):
                    w = p[:j] + (p[i],) + p[j:]
                    yield {(a, w[:a] + w[a + 1 :]): 1 for a in range(k)}

    n = k * (k - 1) // 2 * factorial(m) // factorial(m - k + 1)
    return n - sparse_rank(columns())


def final_test():
    m = Symbol("m")
    tables = {}
    for k in (3, 4):
        values = [(n, final_kernel(k, n)) for n in range(2 * k - 2, 3 * k - 2)]
        tables[k] = interpolate(values, m).expand()
        print(k, values, tables[k], flush=True)

    def full(parts):
        return sum(
            tables[4].subs(m, x) + 4 * tables[3].subs(m, x) * (sum(parts) - len(parts) - x + 1)
            for x in parts
        )

    first, second = small_example()
    assert (full(first), full(second)) == (94116, 94118)
    print("Independent last multiplicities 94116, 94118.")


def direct_tests():
    """Compare compressed characters with ordinary rational ranks on actual words."""
    n = 0
    for k, sizes in [(1, (2, 3)), (2, (3, 5)), (3, (5, 6))]:
        for S in unions(k):
            if k == 3 and len(S) != 1:
                continue
            for d in range(2 * k):
                value = rank(S, k, d, sizes)
                assert value == sampled(S, k, d, (0,) * len(sizes), sizes=sizes), (k, d, S, value)
                n += 1
    print(f"Checked {n} compressed ranks directly on word columns.", flush=True)


def main():
    direct_tests()
    first, second = small_example()
    assert moments(first, 3) == moments(second, 3)
    assert next_difference(first, second, 3) == -2
    assert separation(first, second)[2] < separation(first, second)[3]
    # Repeat the small clusters only. One copy of each sheet is measured.
    large_a = first[:-1] * 7000 + first[-1:]
    large_b = second[:-1] * 7000 + second[-1:]
    assert moments(large_a, 3) == moments(large_b, 3)
    high, low = anchored(large_a, 40)[1], anchored(large_b, 40)[0]
    assert low > high + 1
    print(f"One-reading gap exceeds one at rank {sum(large_a)}.")
    final_test()
    for k in range(2, 12):
        A, B = difference_family(k)
        assert next_difference(A, B, k)
        assert separation(A, B)[2] < separation(A, B)[3]
        assert coefficient(k)
    sets = 0
    for k in range(1, 4):
        for S in unions(k):
            sets += 1
            for d in range(2 * k + 1):
                assert rank(S, k, d, first) == rank(S, k, d, second)
        print(k, sets, "patterns and unions", flush=True)
    assert sets == 35
    print("Every degree on all 35 nonempty pattern unions through arity three verified.")


if __name__ == "__main__":
    main()
