"""Chain counts of representable matroids and exact strictness witnesses.

A rank word is encoded as a string. Each local permutation contributes
one word. Triangular elimination below takes place over the rationals.
Only the Python standard library is needed.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterable, Sequence
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, lcm

from placed import bits


def cumulative(word: str) -> tuple[int, ...]:
    values = [0]
    for digit in word:
        values.append(values[-1] + int(digit))
    return tuple(values)


def schubert(word: str) -> list[int]:
    """Rank on every subset of the generic nested-column matrix."""
    n = len(word)
    ranks = [0] * (1 << n)
    prefix_rank = 0
    for j, digit in enumerate(word):
        prefix_rank += int(digit)
        for s in range(1 << j):
            ranks[s | (1 << j)] = min(prefix_rank, ranks[s] + 1)
    return ranks


def words(ranks: Sequence[int]) -> Counter[str]:
    """Count all permutation rank words by removing their last label."""
    if not ranks or len(ranks) & (len(ranks) - 1):
        raise ValueError("Expected a table indexed by all subsets")
    partial = [Counter({"": 1})]
    for s in range(1, len(ranks)):
        counts: Counter[str] = Counter()
        for i in bits(s):
            rest = s ^ (1 << i)
            digit = str(ranks[s] - ranks[rest])
            for prefix, count in partial[rest].items():
                counts[prefix + digit] += count
        partial.append(counts)
    return partial[-1]


def family(k: int) -> list[str]:
    m = 3 * k
    return sorted(
        "1" * k + "".join("1" if i in selected else "0" for i in range(k, m))
        for selected in combinations(range(k, m), k)
    )


def parity(k: int) -> dict[str, int]:
    return {
        "1" * k + "".join(pairs): (-1) ** pairs.count("01")
        for pairs in product(("10", "01"), repeat=k)
    }


def triangular_witness(k: int) -> tuple[dict[str, int], int]:
    """Find integer block multiplicities with signed word counts c*parity."""
    if k < 2:
        raise ValueError("The connected simple construction uses k >= 2")
    target = parity(k)
    residual = {s: Fraction(target.get(s, 0)) for s in family(k)}
    coeff = {}
    for v, remaining in residual.items():
        if not remaining:
            continue
        column = words(schubert(v))
        assert min(column) == v and sum(column.values()) == factorial(3 * k)
        coeff[v] = remaining / column[v]
        for s, value in column.items():
            residual[s] -= coeff[v] * value
    assert not any(residual.values())
    scale = lcm(*(x.denominator for x in coeff.values()))
    integers = {v: int(scale * x) for v, x in coeff.items()}
    common = gcd(*integers.values())
    assert scale % common == 0
    integers = {v: x // common for v, x in integers.items()}
    assert sum(integers.values()) == 0
    return integers, scale // common


def witness(k: int) -> tuple[dict[str, int], int]:
    """Explicit signed construction. The discrepancy is exactly one flag."""
    if k < 2:
        raise ValueError("The connected simple construction uses k >= 2")
    f, g = [("1" * k, 1)], []
    for _ in range(k):
        g = (
            [(w + "1", s) for w, s in f]
            + [(w + "01", s) for w, s in g]
            + [(w + "10", -s) for w, s in g]
        )
        f = [(w + "0", s) for w, s in g] + [(w + "01", -s) for w, s in f]
    coeff: Counter[str] = Counter()
    for w, s in f:
        coeff[w] += s
    assert sum(coeff.values()) == 0
    assert sum(abs(c) for c in coeff.values()) == len(f)
    return dict(coeff), factorial(k + 1) * 2 ** (k - 1)


def global_rank(k: int, positive: bool) -> list[int]:
    """Direct computation on the whole ground set, intended for k=2."""
    coeff, _ = witness(k)
    blocks = [
        schubert(word)
        for word, mult in coeff.items()
        if (mult > 0) == positive
        for _ in range(abs(mult))
    ]
    m = 3 * k
    if m * len(blocks) > 22:
        raise ValueError("Use the local calculation for the larger witnesses")
    ranks = [0]
    for block in blocks:
        ranks = [min(2 * k, r + b) for b in block for r in ranks]
    return ranks


def global_check() -> None:
    """Check all 2^18 ranks on each side and the special flags directly."""
    t = []
    special = []
    for sign in (True, False):
        ranks = global_rank(2, sign)
        t.append(tutte(ranks))
        assert sum(t[-1].values()) == 2**18
        count = 0
        for mask, r in enumerate(ranks):
            if mask.bit_count() == 5 and r == 4:
                count += sum(
                    ranks[(1 << i) | (1 << j) | (1 << h)] == 3
                    for i, j, h in combinations(bits(mask), 3)
                )
        special.append(count)
    assert t[0] == t[1]
    assert special[0] - special[1] == 1
    assert special[0] <= comb(18, 5) * comb(5, 3)
    print("Full 18-column check, flags (3,5) of ranks (3,4)", *special)


def flag_counts(
    distribution: dict[str, int], positions: Iterable[int]
) -> Counter[tuple[int, ...]]:
    """Joint rank counts on a fixed list of prefix sizes."""
    times = tuple(positions)
    out: Counter[tuple[int, ...]] = Counter()
    for word, weight in distribution.items():
        vector = cumulative(word)
        out[tuple(vector[i] for i in times)] += weight
    return out


def verify_local(k: int, coeff: dict[str, int], scale: int) -> None:
    """Recombine the integer block counts and check all lower marginals."""
    total = Counter()
    for w, mult in coeff.items():
        for v, count in words(schubert(w)).items():
            total[v] += mult * count
    assert {w: t for w, t in total.items() if t} == {
        w: scale * sign for w, sign in parity(k).items()
    }
    for times in combinations(range(3 * k + 1), k - 1):
        assert not any(flag_counts(total, times).values())
    special = tuple(range(k + 1, 3 * k, 2))
    wanted = tuple(range(k + 1, 2 * k + 1))
    assert flag_counts(total, special)[wanted] == scale


def graph_rank(edges: Sequence[tuple[int, int]], vertices: int) -> list[int]:
    """Forest rank by the number of connected components including isolates."""
    out = []
    for s in range(1 << len(edges)):
        comp = list(range(vertices))
        for j in bits(s):
            u, v = edges[j]
            if comp[u] != comp[v]:
                comp = [comp[u] if x == comp[v] else x for x in comp]
        out.append(vertices - len(set(comp)))
    return out


def tutte(ranks: Sequence[int]) -> Counter[tuple[int, int]]:
    return Counter((s.bit_count(), r) for s, r in enumerate(ranks))


def excess(ranks: Sequence[int], a: int, b: int) -> list[int]:
    """For each S, compute max over A contained in S of a |A| - b r(A)."""
    out = [a * s.bit_count() - b * r for s, r in enumerate(ranks)]
    for s in range(1, len(ranks)):
        out[s] = max(out[s], max(out[s ^ (1 << i)] for i in bits(s)))
    return out


def edges(text: str) -> list[tuple[int, int]]:
    return [(int(a), int(b)) for a, b in text.split()]


GRAPHS = (
    edges("02 12 13 24 34 05 15 35 16 26 27 67"),
    edges("02 24 35 45 06 16 36 56 07 17 47 67"),
)


def compare_graphs() -> None:
    pair = [graph_rank(graph, 8) for graph in GRAPHS]
    assert tutte(pair[0]) == tutte(pair[1])
    totals = []
    for ranks in pair:
        data = excess(ranks, 3, 4)
        hist = Counter(data[s] for s in range(4096) if s.bit_count() == 8)
        totals.append(sum(k * v for k, v in hist.items()))
        print(
            "Eight-edge excess", tuple(hist[i] for i in range(5)), "total", totals[-1]
        )
    assert totals == [494, 493]
    left, right = map(words, pair)
    assert sum(left.values()) == sum(right.values()) == factorial(12)
    for i in range(13):
        assert flag_counts(left, [i]) == flag_counts(right, [i])
    for times in combinations(range(1, 12), 2):
        x, y = flag_counts(left, times), flag_counts(right, times)
        if x != y:
            key = min(x - y)
            i, j = times
            normal = factorial(i) * factorial(j - i) * factorial(12 - j)
            print(
                "Flag sizes",
                times,
                "ranks",
                key,
                "counts",
                x[key] // normal,
                y[key] // normal,
            )
            break


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="*", default=[2, 3, 4])
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    compare_graphs()
    global_check()
    for k in args.orders:
        coeff, scale = witness(k)
        verify_local(k, coeff, scale)
        if k <= 4:
            assert triangular_witness(k) == (coeff, scale)
        b = sum(c for c in coeff.values() if c > 0)
        m = 3 * k
        divisor = factorial(k + 1) * 2 ** (k - 1)
        assert scale % divisor == 0
        print(f"k={k}   rank={2 * k}   block types={len(coeff)}   blocks per side={b}")
        print(
            f"columns={m * b}   raw word gap={scale}   flag count gap={scale // divisor}"
        )
        if args.details:
            for w, c in coeff.items():
                print(f"  {c:+d} x {w}")


if __name__ == "__main__":
    main()
