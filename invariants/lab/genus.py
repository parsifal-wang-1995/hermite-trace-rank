"""Independent finite checks of consecutive genus separation.

All coordinates are integer affine points. The genus-two check groups
ordered pairs by their four Venn sizes. It uses only the list of actual
collinear triples, computed again from the coordinates by determinants.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, count, permutations, product
from math import comb, factorial
from random import Random

Point = tuple[int, int]
Triple = frozenset[int]


def labels(g: int) -> int:
    if g < 1:
        raise ValueError("Genus must be positive")
    return max(2, comb(g + 1, 2))


def pencils(t: int, parity: int, extras: int = 0) -> tuple[int, set[Triple]]:
    width = 1 + 2 * t + extras
    triples = set()
    for block in range(2**t):
        if block.bit_count() % 2 == parity:
            hub = block * width
            for e in range(t):
                if not block & (1 << e):
                    triples.add(frozenset((hub, hub + 2 * e + 1, hub + 2 * e + 2)))
    return (2**t) * width, triples


def area(a: Point, b: Point, c: Point) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def coordinates(n: int, triples: set[Triple]) -> list[Point]:
    """Construct the rational representation with no unintended triples."""
    points: dict[int, Point] = {}

    def generic() -> Point:
        for z in count():
            p = (z, z * z)
            if p not in points.values() and all(
                area(a, b, p) != 0 for a, b in combinations(points.values(), 2)
            ):
                return p
        raise ArithmeticError

    for hub in sorted({min(t) for t in triples}):
        points[hub] = generic()
    for triple in sorted(tuple(sorted(t)) for t in triples):
        hub, x, y = triple
        a, b = points[hub]
        for slope in count(1):
            if all(
                z == hub or v - b != slope * (u - a) for z, (u, v) in points.items()
            ):
                break
        for idx in (x, y):
            for shift in count(1):
                p = a + shift, b + slope * shift
                if p in points.values():
                    continue
                if all(
                    {i, j, idx} == set(triple) or area(points[i], points[j], p) != 0
                    for i, j in combinations(points, 2)
                ):
                    points[idx] = p
                    break
    for i in range(n):
        if i not in points:
            points[i] = generic()
    answer = [points[i] for i in range(n)]
    assert len(set(answer)) == n
    assert collinear(answer) == triples
    return answer


def collinear(points: list[Point]) -> set[Triple]:
    return {
        frozenset((i, j, k))
        for i, j, k in combinations(range(len(points)), 3)
        if area(points[i], points[j], points[k]) == 0
    }


def genus_two(n: int, triples: set[Triple]) -> Counter:
    """Every entry of the genus-two Whitney table, with labelled slots."""
    out = Counter()
    d = len(triples)
    joint = Counter(len(a & b) for a, b in permutations(triples, 2))
    for i in range(n + 1):
        for j in range(n + 1):
            for z in range(max(0, i + j - n), min(i, j) + 1):
                sizes = (i, j, z, i + j - z)
                total = comb(n, z) * comb(n - z, i - z) * comb(n - i, j - z)
                base = tuple(min(3, s) for s in sizes)
                if 3 not in sizes:
                    out[sizes, base] += total
                elif i == j == 3 and z < 3:
                    active = d * comb(3, z) * comb(n - 3, 3 - z)
                    common = joint[z]
                    out[sizes, (2, 2, *base[2:])] += common
                    out[sizes, (2, 3, *base[2:])] += active - common
                    out[sizes, (3, 2, *base[2:])] += active - common
                    out[sizes, base] += total - 2 * active + common
                else:
                    # All size-three slots now refer to the very same set.
                    assert total % comb(n, 3) == 0
                    active = total // comb(n, 3) * d
                    out[sizes, tuple(2 if s == 3 else min(s, 3) for s in sizes)] += (
                        active
                    )
                    out[sizes, base] += total - active
    assert min(out.values()) >= 0 and out.total() == 4**n
    return +out


def genus_two_naive(n: int, triples: set[Triple]) -> Counter:
    sets = [frozenset(i for i in range(n) if m & (1 << i)) for m in range(2**n)]
    hist = Counter()
    for a, b in product(sets, repeat=2):
        slots = (a, b, a & b, a | b)
        sizes = tuple(len(s) for s in slots)
        ranks = tuple(2 if s in triples else min(3, len(s)) for s in slots)
        hist[sizes, ranks] += 1
    return hist


def genus_three_entry(n: int, triples: set[Triple]) -> int:
    """Three five-sets, each pair meeting in an active triple."""
    total = 0
    for ab, ac, bc in product(triples, repeat=3):
        common = ab & ac & bc
        if any(s != common for s in (ab & ac, ab & bc, ac & bc)):
            continue
        # The three disjoint remainders each need 5 - (6 - |common|) points.
        size = len(common) - 1
        if size < 0:
            continue
        available = n - len(ab | ac | bc)
        if available >= 3 * size:
            total += (
                comb(available, size)
                * comb(available - size, size)
                * comb(available - 2 * size, size)
            )
    return total


def observed(sets: list[Triple]) -> list[Triple]:
    return [
        *sets,
        *(a & b for a, b in combinations(sets, 2)),
        *(a | b for a, b in combinations(sets, 2)),
    ]


def slot_info(sets: list[Triple], triples: set[Triple]) -> list[tuple[int, int]]:
    return [(len(s), 2 if s in triples else min(3, len(s))) for s in observed(sets)]


def toggle(sets: list[Triple], t: int, d: int = 0) -> list[Triple]:
    width = 1 + 2 * t + d
    seen = set()
    for slot in observed(sets):
        if len(slot) != 3:
            continue
        hub, a, b = sorted(slot)
        if hub % width == 0 and b == a + 1 and (a - hub) % 2 and b <= hub + 2 * t:
            seen.add((a - hub - 1) // 2)
    if len(seen) == t:
        return sets
    bit = 1 << min(set(range(t)) - seen)

    def move(v: int) -> int:
        hub, local = divmod(v, width)
        return (hub ^ bit) * width + local

    return [frozenset(move(v) for v in s) for s in sets]


def test_toggle(g: int, seed: int = 23421, trials: int = 1000) -> None:
    t = labels(g)
    rng = Random(seed + g)
    n, left = pencils(t, 0)
    _, right = pencils(t, 1)
    # Mix active and inactive candidates with unconstrained sparse sets.
    pool = sorted(left | right, key=lambda s: sorted(s))
    for _ in range(trials):
        sets = [
            rng.choice(pool)
            if rng.randrange(2)
            else frozenset(rng.sample(range(n), rng.randrange(min(n, 12) + 1)))
            for _ in range(g)
        ]
        turned = toggle(sets, t)
        assert toggle(turned, t) == sets
        assert slot_info(sets, left) == slot_info(turned, right)


def main() -> None:
    for ts in [{frozenset((0, 1, 2))}, {frozenset((0, 1, 2)), frozenset((0, 3, 4))}]:
        assert genus_two(7, ts) == genus_two_naive(7, ts)
    for g in (1, 2):
        n, left = pencils(labels(g), 0)
        _, right = pencils(labels(g), 1)
        actual = [collinear(coordinates(n, ts)) for ts in (left, right)]
        assert len(actual[0]) == len(actual[1])
        a, b = [genus_two(n, ts) for ts in actual]
        if g == 1:
            key = ((3, 3, 1, 5), (2, 2, 1, 3))
            assert a[key] - b[key] == factorial(labels(g))
            print(
                "g=1",
                n,
                "points, active triples",
                len(left),
                "genus-2 entry",
                a[key],
                b[key],
            )
        else:
            assert a == b
            counts = [genus_three_entry(n, ts) for ts in actual]
            assert counts[0] - counts[1] == factorial(labels(g))
            print(
                "g=2", n, "points, active triples", len(left), "genus-3 entry", *counts
            )
            print(
                "Matched all", len(a), "nonzero genus-2 coefficients, total", a.total()
            )
    for g in range(1, 5):
        test_toggle(g)
    print("4,000 reversible tuple tests passed")


if __name__ == "__main__":
    main()
