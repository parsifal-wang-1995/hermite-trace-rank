"""Small indices and the general two-branch obstructions, in exact arithmetic."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations, product
from math import lcm

from adaptive_branches import Reader
from branch_filtrations import hilbert
from branch_prices import TwoBranches
from placed import bits, mask_of
from repetition_budget import decode_square, read_h


def tail_rows(e, depth):
    return [
        tuple({d * b + j: 1} if k == i else {} for k in range(2))
        for i, (d, b) in enumerate(zip(e, depth))
        for j in range(d)
    ]


def quota_model(e, rows, depth):
    """Compute every minor order independently of the two-price formulas.

    The generator matrix consists of a few special rows and a diagonal
    tail. Minimize over the columns assigned to the special rows. On
    the complement any nonzero term must use the diagonal entries.
    """
    n = sum(e)
    L = lcm(*e)
    slots = [(i, j) for i, d in enumerate(e) for j in range(d)]
    tail = [L * depth[i] + L * j // e[i] for i, j in slots]
    matrix = [
        [
            [(a * L // e[i], c) for a, c in row[i].items() if a % e[i] == j]
            for i, j in slots
        ]
        for row in rows
    ]
    specials = [(0, 0)]
    for k in range(1, min(len(rows), n) + 1):
        for C in combinations(range(n), k):
            for R in combinations(range(len(rows)), k):
                m = defaultdict(int)
                for p in permutations(C):
                    sign = (-1) ** sum(
                        a > b for i, a in enumerate(p) for b in p[i + 1 :]
                    )
                    for term in product(*(matrix[r][c] for r, c in zip(R, p))):
                        t = 0
                        w = sign
                        for a, b in term:
                            t += a
                            w *= b
                        m[t] += w
                if any(m.values()):
                    specials.append(
                        (
                            mask_of(C),
                            min(t for t, w in m.items() if w) - sum(tail[a] for a in C),
                        )
                    )
    D = {}
    for s in range(1 << n):
        t = sum(tail[i] for i in bits(s))
        order = t + min(c for m, c in specials if not m & ~s)
        qr = tuple(sum(slots[j][0] == i for j in bits(s)) for i in (0, 1))
        D[qr] = min(D.get(qr, order), order)
    # All breakpoints occur at integer prices in pi-units. Grouped
    # minimizers give each active line on the open sectors.
    P = max(tail)
    lines = set()
    for k in range(-P - 1, P + 1):
        choices = []
        for t in range(n + 1):
            candidates = [
                (2 * d - j * (2 * k + 1), j, d) for (i, j), d in D.items() if i + j == t
            ]
            first = min(candidates)
            assert sum(h[0] == first[0] for h in candidates) == 1
            choices.append(first)
        pv = [[], []]
        for (_, i, p), (_, j, w) in pairwise(choices):
            assert 0 <= j - i <= 1
            pv[j - i].append(w - p)
        lines.add(tuple(tuple(sorted(l)) for l in pv))

    def oracle(q):
        return TwoBranches(
            e, [tuple(sum(q**d for d in col) for col in line) for line in lines]
        )

    return D, oracle, lines


def two_two():
    e = (2, 2)
    # All subspaces of dimensions 0,1,2,3 sampled by ternary
    # representatives or their annihilators on the three extra modes.
    vectors = [v for v in product((-1, 0, 1), repeat=3) if v > (0, 0, 0)]
    plane = []
    for v in vectors:
        i = next(k for k, a in enumerate(v) if a)
        plane.append(
            [
                tuple(int(l == j) - v[j] * int(l == i) for l in range(3))
                for j in range(3)
                if j != i
            ]
        )
    spaces = [[], [(1, 0, 0), (0, 1, 0), (0, 0, 1)], *[[v] for v in vectors], *plane]
    q = F(201, 205)
    common = {}
    heights = defaultdict(set)
    tests = 0
    for N, W in product(range(1, 4), spaces):
        rows = [({0: 1}, {0: 1})] + [
            ({2 * N: a, 2 * N + 1: b}, {2 * N + 1: c}) for a, b, c in W
        ]
        D, oracle, _ = quota_model(e, rows, (N + 1, N + 1))
        cost = oracle(q)
        boundary = {}
        for sign in (1, -1):
            hit, cols = decode_square(e, q, 9, cost((1, 2)[::sign]))
            assert hit == 9
            a, b = cols
            assert len(a) == len(b) == 2
            for idx, height in [
                ((0, 0), 0),
                ((0, 1), min(b)),
                ((0, 2), sum(b)),
                ((1, 2), sum(b) + min(a)),
                ((2, 2), sum(b) + sum(a)),
            ]:
                assert boundary.setdefault(idx[::sign], height) == D[idx[::sign]]
        ext = tuple(boundary[k] for k in sorted(boundary))
        value = cost((1, 1))
        key = (ext, str(value))
        heights[ext].add(D[1, 1])
        assert common.setdefault(key, D) == D
        tests += 1
    assert len(common) > len(heights)
    example = [({0: 1}, {0: 1}), ({3: 1}, {2: 1}), ({}, {3: 1})]
    rev = [pair[::-1] for pair in example]
    a, b = [quota_model(e, r, (2, 2)) for r in (example, rev)]
    assert a[0] != b[0] and a[0][2, 2] == b[0][2, 2] == 10
    assert [hilbert(e, r, (3, 4)) for r in (example, rev)] == [4, 3]
    assert a[2] == {v[::-1] for v in b[2]}
    print(
        f"Index 2+2. {tests} rings, {len(heights)} extreme signatures, {len(common)} tables after the center. Swapped example H(3,4)=4,3."
    )


def one_f():
    for f in (2, 3, 5):
        e = (1, f)
        N = 4
        cases = []
        plain = {}
        for branch in (False, True):
            rows = [({0: 1}, {0: 1}), ({1: 1}, {f * N + 1: 1} if branch else {})]
            D, oracle, _ = quota_model(e, rows, (2, N + 1))
            cases.append(D)
            for q in (F(1, 2), F(11, 13), F(501, 503)):
                p = oracle(q)
                assert plain.setdefault(q, p((1, 1))) == p((1, 1))
            assert hilbert(e, rows, (0, f * N + 2)) == N + 1 + branch
        assert cases[0][0, 2] != cases[1][0, 2]
        assert all(cases[0][1, k] == cases[1][1, k] for k in range(f + 1))
    print(
        "Indices 1+2, 1+3, 1+5. The joint Smith lists agree, the singleton data differ."
    )


def obstruction(e, f, N, crossed):
    sizes = (e, f)
    L = lcm(*sizes)
    j, k = (2, 1) if crossed else (1, 2)
    rows = [({0: 1}, {0: 1}), ({e: 1}, {f * N + j: 1}), ({e + 1: 1}, {f * N + k: 1})]
    depths = (2, N + 1)
    D, oracle, lines = quota_model(sizes, rows, depths)
    tail = tail_rows(sizes, depths)
    defect = 2 * e + (f - 1) * (N + 1) - 2
    assert F(D[e, f], L) - F(e + f - 2, 2) == defect
    assert hilbert(sizes, rows + tail, (e + 1, f * N + 2)) == N + 2 + crossed
    return D, oracle, lines, rows + tail


def general():
    tests = 0
    for (e, f), N in product([(2, 3), (2, 5), (3, 3), (4, 3), (4, 6)], (6, 9, 15)):
        sizes = (e, f)
        L = lcm(*sizes)
        A, B = [obstruction(e, f, N, crossed) for crossed in (False, True)]
        assert A[0] != B[0]
        assert all(A[0][k] == B[0][k] for k in A[0] if k[0] in (0, e) or k[1] in (0, f))
        for q in (F(1, 2), F(37, 41), F(501, 503)):
            s, t = A[1](q), B[1](q)
            assert s((1, 1)) == t((1, 1))
            lo = L * (N - 1) + L // f - L // e
            hi = L * (N - 1) + 2 * L // f
            for j in range(lo - 2, hi + 3):
                z = q ** (-j)
                a, b = s.mass((1, z)), t.mass((1, z))
                assert a <= b and (a < b) == (lo < j < hi)
                tests += 1
        if N == 6:
            for data in (A, B):
                r = Reader(sizes, L * (N + 2), data[1], True)
                sectors = r.run()
                ell = (e + 1, f * N + 2)
                assert read_h(sizes, ell, sectors) == hilbert(sizes, data[3], ell)
    print(
        f"General matching obstructions. 15 ring pairs, {tests} price comparisons, ten adaptive inversions."
    )


def main():
    two_two()
    one_f()
    general()


if __name__ == "__main__":
    main()
