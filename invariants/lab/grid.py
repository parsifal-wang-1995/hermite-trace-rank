"""The exact two-power criterion, including rational counterexamples.

No symbolic-geometry library is needed for the line incidences.
Degree tables use the signed minimum-basis formula of Theorem A.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, count
from math import comb

from reciprocal import binary_table, subset_transform, value_direct

Point = tuple[int, int, int]


def det(a: Point, b: Point, c: Point) -> int:
    x, y, z = a
    u, v, w = b
    i, j, k = c
    return x * (v * k - w * j) - y * (u * k - w * i) + z * (u * j - v * i)


def lines_of(v: list[Point]) -> set[int]:
    """All rank-two flats, encoded as subsets of the labels."""
    lines = set()
    for i, j in combinations(range(len(v)), 2):
        line = sum(1 << k for k, p in enumerate(v) if det(v[i], v[j], p) == 0)
        assert line != (1 << len(v)) - 1
        lines.add(line)
    assert sum(comb(l.bit_count(), 2) for l in lines) == comb(len(v), 2)
    return lines


def attach(v: list[Point], hub: int, size: int) -> int:
    """Attach a private line, checking each new point against every old secant."""
    p = v[hub]
    ray = 1 << hub
    for t in count(1):
        direction = (1, t, t * t)
        if all(det(p, direction, x) for i, x in enumerate(v) if i != hub):
            break
    for t in count(1):
        x = tuple(a + t * b for a, b in zip(p, direction))
        if any(
            not det(v[i], v[j], x) and not (ray >> i & 1 and ray >> j & 1)
            for i, j in combinations(range(len(v)), 2)
        ):
            continue
        ray |= 1 << len(v)
        v.append(x)
        if ray.bit_count() == size:
            return ray
    raise ArithmeticError


def points(q: int, swapped: bool, marks: bool):
    assert q >= 2
    # Lex order, two points at infinity. For q>=3 avoid extra triples
    # by taking the row and column spacings on different scales.
    v = [(0, 0, 1), (0, 1, 0)] + [
        (1, i, (q + 2) ** j - 1 if q > 2 else j) for i in range(q) for j in range(q)
    ]
    if swapped:
        v[0], v[1] = v[1], v[0]
    expected = set()
    for i in range(q):
        expected.add((1 << int(swapped)) + sum(1 << (2 + q * i + j) for j in range(q)))
        expected.add(
            (1 << int(not swapped)) + sum(1 << (2 + q * j + i) for j in range(q))
        )
    if marks:
        sizes = sorted(set(range(3, 7)) - {q + 1})[:3]
        for hub, size in zip((0, 2, 3), sizes):
            expected.add(attach(v, hub, size))
    lines = lines_of(v)
    assert {l for l in lines if l.bit_count() > 2} == expected
    if marks:
        marked = []
        for size in sizes:
            (line,) = [l for l in lines if l.bit_count() == size]
            pts = [
                i
                for i in range(len(v))
                if line >> i & 1
                and any(l.bit_count() == q + 1 and l >> i & 1 for l in lines)
            ]
            (p,) = pts
            marked.append(p)
        assert marked == [0, 2, 3]
        assert (det(*(v[i] for i in marked)) != 0) == swapped
    return v, lines


def coefficients(n: int, lines: set[int], a: int, b: int):
    """Closed form for all nonzero transform coefficients in rank three."""
    p = sum(l.bit_count() - 1 for l in lines)
    direction = [sum((l >> i) & 1 for l in lines) for i in range(n)]
    f = {
        0: -1 + n * b - p * b**2 + (1 - n + p) * b**3,
        (1 << n) - 1: -(b**3) + n * a * b**2 - p * a**2 * b + (1 - n + p) * a**3,
    }
    for i, m in enumerate(direction):
        f[1 << i] = (a - b) * (1 - m * b + (m - 1) * b**2)
    for l in lines:
        f[l] = (b - a) * (b - (l.bit_count() - 1) * a) * (b - 1)
    return {x: y for x, y in f.items() if y}


def table(n: int, lines: set[int], a: int, b: int):
    """Compare a complete degree table to the independent line calculation."""
    ranks = [min(s.bit_count(), 3) for s in range(2**n)]
    for l in lines:
        s = l
        while s:
            ranks[s] = min(ranks[s], 2)
            s = (s - 1) & l
    values = binary_table(ranks, a, b)
    if n <= 11:
        masks = range(2**n) if n <= 6 else [0, 13, 74, 887, 1234, 2**n - 1]
        assert all(values[mask] == value_direct(ranks, mask, a, b) for mask in masks)
    h = values.copy()
    subset_transform(h, -1)
    assert {i: e for i, e in enumerate(h) if e} == coefficients(n, lines, a, b)
    return values


def main():
    for q in (2, 3, 4, 5, 7, 11):
        for marks in (False, True):
            (u, x), (v, y) = [points(q, b, marks) for b in (False, True)]
            n = len(u)
            assert n == len(v) and x != y
            for a in (1, 2, 5):
                assert coefficients(n, x, a, a * q) == coefficients(n, y, a, a * q)
            assert coefficients(n, x, 2, 3) != coefficients(n, y, 2, 3)
            if n <= 18:
                left, right = [table(n, z, 2, 2 * q) for z in (x, y)]
                assert left == right
            if q == 2 and not marks:
                assert Counter(left) == Counter(
                    231
                    - 42 * s.bit_count()
                    + 12 * sum(l & s == l for l in x if l.bit_count() == 2)
                    for s in range(64)
                )
                assert left[13] == right[13] == 105
                for a in range(1, 8):
                    for b in range(a + 1, 18):
                        assert (table(n, x, a, b) == table(n, y, a, b)) == (b == 2 * a)
                assert [table(n, z, 2, 3)[13] for z in (x, y)] == [48, 50]
                print(
                    "Six points, all 64 assignments, (2,4) collision and (2,3) separation OK"
                )
            print(
                f"q={q}, n={n}, marks={marks}, identical at (a,{q}a), separate at (2,3)"
            )


if __name__ == "__main__":
    main()
