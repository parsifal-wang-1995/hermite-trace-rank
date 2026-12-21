"""Local variance collision, checked against exact solution series and Hessians.

The even decoder receives scalar colengths, not coordinate or sign labels.
All inputs to it are in units of the square root of the base parameter.
The series check uses the local quadratic equation, independently of the
Hilbert function and of the proposed centered Smith list.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from sympy import Rational as Q

from collision_cube import (
    by_degrees, directions, pivots, project, rank, sheets, values,
)
from variance_modes import center, parameter, positions, score


def centered_smith(p, r):
    points = sheets(p)
    d = p-1
    e = 2 if p % 2 == 0 else 1
    b = comb(p, p//2)//2 if e == 2 else 0
    # Exponents of the square roots of the Hessian determinants,
    # measured on the splitting ring. Clear all denominators together.
    shifts = [(d - p//2) if 2*z.bit_count() == p else 0 for z in points]
    cleared = pivots(values(p, r, points), 2*p+1, column_shifts=shifts)
    result = Counter(F(i, e) - F(d, 2) for i in cleared)
    expected = Counter({j - F(d, 2): comb(d, j) for j in range(d+1)})
    expected[0] += b
    assert result == expected
    base = sum(by_degrees(p, points))
    assert 2*base == e*(d*2**d + b)
    second = 2*sum(k*k*v for k, v in result.items())
    assert second == d*2**(d-1)
    print(f"p={p}, r={r}: {len(points)} sheets, disc {2*base//e}, "
          f"centered midpoint second variation {second}, zeros {result[0]}")


def decode(p, labels, loss):
    """Use first variations through size four, with no marked sheet."""
    # A pair with both sheets unramified is the only kind of order two.
    u = set()
    for i, j in combinations(labels, 2):
        if loss((i, j)) == 2:
            u.update((i, j))
    test = min(u)
    ramified = set(labels) - u
    mate = {}
    for i, j in combinations(sorted(ramified), 2):
        if loss((test, i, j)) == 3:
            assert i not in mate and j not in mate
            mate[i], mate[j] = j, i
    assert set(mate) == ramified
    folded = sorted(i for i in mate if i < mate[i])
    classes = sorted(u) + folded
    assert len(classes) == 2**(p-1)
    freq = Counter()
    used = 0
    circuits = []
    for group in combinations(classes, 4):
        count = len(u.intersection(group))
        if count == 0:
            continue
        used += 1
        if loss(group) > count + 2:
            circuits.append(group)
            for i, j in combinations(group, 2):
                freq[i, j] += 1
                freq[j, i] += 1
    inverse = {2**(h-1) + 2**(p-1-h) - 2: h for h in range(1, p//2+1)}
    anchors = [i for i in u if all(inverse[freq[i, j]] == p//2 for j in folded)]
    assert len(anchors) == 1
    anchor = anchors[0]
    out = {i: (None, p//2-1) for i in ramified}
    out[anchor] = (0, p-1)
    for i in u - {anchor}:
        distance = inverse[freq[anchor, i]]
        out[i] = (distance, p-1-distance)
    # Reconstruct the folded sign coordinates from the anchor and the
    # p single-coordinate neighbours, using only mixed four-sets.
    reps = {anchor: 0}
    singletons = sorted(i for i in u if out[i][0] == 1)
    assert len(singletons) == p
    flips = []
    for neighbour in singletons:
        toggle = {anchor: neighbour, neighbour: anchor}
        for group in circuits:
            if anchor in group and neighbour in group:
                a, b = set(group) - {anchor, neighbour}
                assert a not in toggle and b not in toggle
                toggle[a] = b
                toggle[b] = a
        assert len(toggle) == len(classes)
        flips.append(toggle)
    for x in directions(p):
        i = anchor
        for j, toggle in enumerate(flips):
            if x >> j & 1:
                i = toggle[i]
        reps[i] = x
    assert len(reps) == len(classes)
    return anchor, out, mate, used, reps


def orient(p, reps, mate, loss):
    """Recover the choice of lifts up to one common reversal for p>=6."""
    edges = {i: {} for i in reps if i in mate}
    count = 0
    for group in combinations(edges, 4):
        cols = [[1-2*((reps[i] >> j) & 1) for j in range(p)] for i in group]
        if rank(cols) == 4:
            continue
        count += 1
        # Solve the unique signed relation on the known directions.
        coeff = [(1, *b) for b in product((-1, 1), repeat=3)
                 if all(sum(u*v for u, v in zip(row, (1, *b))) == 0
                        for row in zip(*cols))]
        assert len(coeff) == 1
        dependent = []
        for choice in product((-1, 1), repeat=4):
            test = tuple(i if x == 1 else mate[i] for i, x in zip(group, choice))
            if loss(test) > 3:
                dependent.append(choice)
        assert len(dependent) == 6
        for i, j in combinations(range(4), 2):
            a, b = group[i], group[j]
            same = sum(choice[i] == choice[j] for choice in dependent)
            assert same in (2, 4)
            relation = (1 if same == 2 else -1) * coeff[0][i] * coeff[0][j]
            assert edges[a].setdefault(b, relation) == relation
            edges[b][a] = relation
    signs = {min(edges): 1}
    stack = list(signs)
    while stack:
        i = stack.pop()
        for j, v in edges[i].items():
            if j not in signs:
                stack.append(j)
            assert signs.setdefault(j, v*signs[i]) == v*signs[i]
    assert len(signs) == len(edges)
    print(f"p={p}: {count} balanced circuits connect {len(edges)} directions")
    return signs


def recover_even(p):
    rng = Random(1021+p)
    original = sheets(p)
    n = len(original)
    labels = list(range(n))
    rng.shuffle(labels)
    lookup = dict(zip(labels, original))
    series = dict(zip(labels, values(p, 3, original)))
    signs = {i: [1-2*((x >> j) & 1) for j in range(p)] for i, x in lookup.items()}
    exact = queries = 0

    def loss(group):
        nonlocal exact, queries
        queries += 1
        if len(group) < 4 or p == 4 or rng.randrange(200) == 0:
            exact += 1
            orders = pivots([series[i] for i in group], 2*p+1)
            assert orders == by_degrees(p, [lookup[i] for i in group])
            return sum(orders)
        # Only the threshold bit is used on quadruples. Evaluate its
        # leading determinant by exact rank for all other p=6 queries.
        count = sum(bool(sum(signs[i])) for i in group)
        if not count:
            return 3 + (rank([[1, *signs[i]] for i in group]) < 4)
        return count + 2 + (rank([signs[i] for i in group]) < 4)

    anchor, out, mates, used, reps = decode(p, range(n), loss)
    assert lookup[anchor] == 0
    perm = {}
    for i, x in reps.items():
        if x.bit_count() == 1:
            old = lookup[i]
            perm[x] = old if old.bit_count() == 1 else old ^ ((1 << p)-1)
    named = {i: sum(v for u, v in perm.items() if x & u) for i, x in reps.items()}
    assert all(project(p, x) == project(p, lookup[i]) for i, x in named.items())
    assert all(project(p, lookup[u]) == project(p, lookup[v]) for u, v in mates.items())
    for i, x in lookup.items():
        h = min(x.bit_count(), p-x.bit_count())
        assert out[i] == ((None, h-1) if 2*h == p else (h, p-1-h))
    # Direct restricted-Hessian computations at rational points on each
    # orbit. Use the near-collision part of the parametrized branch.
    for r in (1, 3):
        wall = 2*p+Q(p*p, r)
        for h in range(p//2+1):
            index = out[labels[original.index((1 << h)-1)]]
            for side, k in enumerate((h, p-h)):
                if index[side] is None:
                    continue
                if h == 0:
                    sample = wall + Q(2*side-1, 1000)
                    y = center(p, r, sample)
                else:
                    ratio = Q(1001, 1000)
                    sample = parameter(p, r, k, ratio)
                    y = positions(p, r, k, ratio)
                assert (sample > wall) == bool(side)
                assert score(p, r, sample, y) == index[side]
    signsums = [sum((-1)**v[j] for v in out.values() if v[j] is not None) for j in (0, 1)]
    assert signsums == [(-1)**(p//2-1)*comb(p-1, p//2-1)]*2
    print(f"p={p}: no mark, {used} four-sets, {exact}/{queries} series checks, "
          f"both alternating sums {signsums[0]}")


    if p >= 6:
        choices = orient(p, reps, mates, loss)
        assert len({(named[i] == lookup[i]) == (sgn == 1)
                    for i, sgn in choices.items()}) == 1
    else:
        # In dimension four the balanced pairs can be flipped independently.
        seen = {}
        for mask in range(1 << n):
            subset = [original[i] for i in range(n) if mask >> i & 1]
            key = tuple(sorted(project(p, x) for x in subset))
            orders = by_degrees(p, subset)
            assert seen.setdefault(key, orders) == orders
        print(f"p=4: all {1 << n} restrictions checked for lift invariance")


def check_jet_bound():
    # In the negative truncation only degrees below p/2 matter.
    # Check injectivity on unbalanced directions directly.
    from collision_cube import characters
    for p in (4, 6, 8):
        u = [x for x in directions(p) if 2*x.bit_count() != p]
        assert rank(characters(p, p//2-1, u)) == 2**(p-2)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true",
                        help="also run the slower 64- and 163-sheet series tests")
    args = parser.parse_args()
    check_jet_bound()
    for size in (3, 4, 5, 6):
        centered_smith(size, 2)
    for size in (4, 6):
        recover_even(size)
    if args.extended:
        for size in (7, 8):
            centered_smith(size, 1)
