"""Exact checks for the marked four-point theorem in the main paper."""
from collections import Counter
from itertools import combinations
from random import Random

from sympy import Rational as Q

from collision_cube import by_degrees, pivots, values
from variance_modes import center, parameter, positions, score


def decode(p, labels, anchor, readings):
    """Input is an opaque label set and squared midpoint values at exp(-2s)=1/2."""
    distances = {
        2 ** (d - 1) + 2 ** (p - 1 - d) - 2: d for d in range(1, (p + 1) // 2)
    }
    counts = Counter()
    for triple in combinations([a for a in labels if a != anchor], 3):
        z2 = readings[frozenset(triple)]
        assert z2 in (9, 10)
        if z2 == 9:
            counts.update(triple)
    result = {anchor: (0, p - 1)}
    for a in labels:
        if a != anchor:
            d = distances[counts[a]]
            result[a] = (d, p - 1 - d)
    return result


def experiment(p):
    rng = Random(101 + p)
    ids = list(range(2 ** (p - 1)))
    rng.shuffle(ids)
    anchor = ids[0]
    readings = {}
    for triple in combinations(range(1, len(ids)), 3):
        group = (0, *triple)
        orders = by_degrees(p, group)
        if p <= 5:
            assert pivots(values(p, 2, group), 2 * p + 1) == orders
        assert orders in ((0, 1, 1, 1), (0, 1, 1, 2))
        readings[frozenset(ids[u] for u in triple)] = sum(Q(4, 2**h) for h in orders)
    decoded = decode(p, sorted(ids), anchor, readings)
    for u, key in enumerate(ids):
        d = min(u.bit_count(), p - u.bit_count())
        assert decoded[key] == (d, p - 1 - d)
    for q in (1, 2, 5):
        wall = 2 * p + Q(p**2, q)
        for d in range((p + 1) // 2):
            key = ids[2**d - 1]
            for side, k in enumerate((d, p - d)):
                if d:
                    x = Q(1001, 1000)
                    sample = parameter(p, q, k, x)
                    y = positions(p, q, k, x)
                else:
                    sample = wall + Q(2 * side - 1, 1000)
                    y = center(p, q, sample)
                assert (sample > wall) == bool(side)
                assert score(p, q, sample, y) == decoded[key][side]
    print(f"p={p}, {len(ids)} labels, {len(readings)} anchored tests, "
          f"{sum(v == 9 for v in readings.values())} rectangles, both indices verified")


if __name__ == "__main__":
    for size in (3, 5, 7):
        experiment(size)
