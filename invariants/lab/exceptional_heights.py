"""Exceptional height charts, from approximate positions to a verified decoder.

Use the first n entries in TARGET, with the leading term bounds in POWERS.
Labels in the Python API run from 0 to n-1 in order of increasing height.
The optional CSV uses labels 1 to n, as in the paper. The three data sets
are E6 positive, E7 and E8. For negative E6 reverse and negate the heights,
and reverse the index list replacing j by 2-j. Completeness uses Goryunov,
Corollary A6. The finite checks concern the real solutions and all signs.
"""

import csv
import gzip
from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from d_inverse import betweenness
from e6_orientation import recover as e6_indices
from flint import arb, arb_mat, ctx

if not __debug__:
    raise SystemExit("Verification requires Python assertions.")

SEEDS = Path(__file__).parent / "data/exceptional_heights.txt.gz"
POWERS = {6: -14, 7: -19, 8: -23}
TARGET = (0, 7, 11, 12, 13, 14, 17, 18)


# column order used for the miniversal coefficients, with (P,A) throughout
def params(n):
    if n == 6:
        return 3, 3
    if n == 7:
        return 5, 2
    return 4, 4


def data(n, v, h):
    """Equations for heights and stationarity, their derivative, Hessians and values."""
    k, na = params(n)
    val = []
    diff = []
    hess = []
    M = []
    for i in range(n):
        x, y = v[n + i], v[2 * n + i]
        w = [arb(1), y, y * y, y**3, y**4, y**5]
        dw = [arb(0), arb(1), 2 * y, 3 * w[2], 4 * w[3]]
        ddw = [arb(0), arb(0), arb(2), 6 * y, 12 * w[2]]
        P = sum(v[j] * w[j] for j in range(k))
        p = sum(v[j] * dw[j] for j in range(1, k))
        pp = sum(v[j] * ddw[j] for j in range(2, k))
        A = sum(v[k + j] * w[j] for j in range(na))
        a = sum(v[k + j] * dw[j] for j in range(1, na))
        aa = sum((v[k + j] * ddw[j] for j in range(2, na)), arb(0))
        if n == 6:
            P += w[4] / 4
            p += w[3]
            pp += 3 * w[2]
        elif n == 7:
            A += w[3]
            a += 3 * w[2]
            aa += 6 * y
        else:
            P += w[5] / 5
            p += w[4]
            pp += 4 * w[3]
        F = x**3 / 3 + A * x + P
        fx = x * x + A
        fy = a * x + p
        xx = 2 * x
        xy = a
        yy = aa * x + pp
        val.extend([F - h[i], fx, fy])
        hess.append((xx, xy, yy))
        extra = [arb(0)] * (2 * n)
        basis = w[:k] + [x * z for z in w[:na]]
        M.append(basis)
        for coeff, b, c in (
            (basis, fx, fy),
            ([0] * k + w[:na], xx, xy),
            (dw[:k] + [x * z for z in dw[:na]], xy, yy),
        ):
            extra[i] = b
            extra[n + i] = c
            diff.append(coeff + extra)
    return arb_mat([[x] for x in val]), arb_mat(diff), hess, M


def certify(n, seed):
    """Refine approximate critical points, then verify a parametric contraction."""
    eps = POWERS[n]
    assert len(seed) == 2 * n
    h = list(map(arb, TARGET[:n]))
    # At fixed positions the height equations alone are linear in the parameters.
    # This and the four subsequent updates only propose a dyadic center.
    init = [arb(0)] * n + list(map(arb, seed))
    r, _, _, M = data(n, init, h)
    co = arb_mat(M).solve(arb_mat([[-r[3 * i, 0]] for i in range(n)]))
    v = co.mid().entries() + init[n:]
    for _ in range(4):
        r, J, _, _ = data(n, v, h)
        update = J.solve(r)
        v = [(x - y).mid() for x, y in zip(v, update.entries())]
    # Certification starts here. All inequalities concern the original system.
    delta = arb((1, eps))
    residual, J, _, _ = data(n, v, [t + arb(0, delta) for t in h])
    C = J.inv().mid()
    radii = [
        3 * delta * max(arb(1), sum(abs(x) for x in row[::3])).abs_upper() for row in C.tolist()
    ]
    ball = [x + arb(0, a) for x, a in zip(v, radii)]
    _, Jac, H, M = data(n, ball, h)
    K = C * Jac
    for j in range(3 * n):
        K[j, j] -= 1
    for row, a in zip(K.tolist(), radii):
        assert 4 * sum(abs(x).abs_upper() * r for x, r in zip(row, radii)) < a
    for x, a in zip((C * residual).entries(), radii):
        assert 5 * x.abs_upper() < 2 * a
    return ball, H, M


def signs(n, ball, H, M):
    """Return inertia and the signs of the two smallest nontrivial flags.
    The complementary minor argument requires checking through floor(n/2).
    """
    if n == 6:
        # Omit the companion solution obtained by reflection in Y.
        assert ball[2 * n] < ball[2 * n + 1]
    idx = []
    for xx, xy, yy in H:
        det = xx * yy - xy * xy
        if det < 0:
            idx.append(1)
        else:
            assert det > 0 and (xx > 0 or xx < 0)
            idx.append(int(xx < 0) * 2)
    wx, wy = {6: (4, 3), 7: (3, 2), 8: (5, 3)}[n]
    k, na = params(n)
    weights = [wy * j for j in range(k)] + [wx + wy * j for j in range(na)]
    order = sorted(range(n), key=weights.__getitem__)
    matrix = [[row[i] for i in order] for row in M]
    bits = []
    for j in range(2, n // 2 + 1):
        row = []
        for I in combinations(range(n), j):
            d = arb_mat([matrix[i][:j] for i in I]).det()
            if not (d > 0 or d < 0):
                # Translate the coordinates by exact dyadic constants and
                # recompute the same determinant with tighter enclosures.
                for base in I:
                    yy = matrix[base][1].mid()
                    xx = matrix[base][2].mid()
                    shifted = []
                    for label in I:
                        y = matrix[label][1] - yy
                        x = matrix[label][2] - xx
                        shifted.append([1, y, x, y * y][:j])
                    d = arb_mat(shifted).det()
                    if d > 0 or d < 0:
                        break
            if not (d > 0 or d < 0):
                raise ArithmeticError((j, I, d))
            row.append(1 if d > 0 else -1)
        bits.append(tuple(z * row[0] for z in row))
    return (tuple(idx), *bits)


@lru_cache(None)
def subindex(n, k):
    return {I: j for j, I in enumerate(combinations(range(n), k))}


@dataclass(frozen=True)
class Cell:
    label: int
    morse: tuple
    directions: tuple
    triangles: tuple
    fourths: tuple = ()

    def probe(self, S, i, j):
        """Positive test from cofactor signs or the complementary test identity."""
        S = tuple(sorted(S))
        n = len(self.morse)
        if (
            len(set(S)) != len(S)
            or not set(S) <= set(range(n))
            or i == j
            or i not in S
            or j not in S
        ):
            raise ValueError("Need two different labels in a set of size three or four.")
        if len(S) == 2:
            return True
        if len(S) - 1 > n // 2:
            complement = (set(range(n)) - set(S)) | {i, j}
            return self.probe(complement, i, j) == bool((self.morse[i] + self.morse[j]) % 2)
        bits = (self.directions, self.triangles, self.fourths)[len(S) - 3]

        def sign(a):
            col = tuple(u for u in S if u != a)
            return (-1) ** S.index(a) * bits[subindex(n, len(col))[col]]

        return sign(i) != sign(j)

    def order(self):
        """Read Y order up to reversal, using positive tests on triples."""
        return tuple(
            betweenness(list(range(len(self.morse))), lambda i, j, k: self.probe((i, j, k), i, j))
        )

    def determinant_signs(self):
        raw = tuple((-1) ** j for j in self.morse)
        return tuple(v * raw[0] for v in raw)


def atlas(n):
    """Verify each chart over the full closed box. Return exactly one entry per class."""
    if n not in POWERS:
        raise ValueError("Use 6, 7 or 8.")
    cells = []
    with ctx.workprec(310), gzip.open(SEEDS, "rt", encoding="ascii") as f:
        for line in f:
            size, *seed = line.split()
            if int(size) != n:
                continue
            bits = signs(n, *certify(n, seed))
            cells.append(Cell(len(cells) + 1, *bits))
    assert len(cells) * (2 if n == 6 else 1) == {6: 82, 7: 768, 8: 4056}[n]
    assert len({(c.directions, c.triangles) for c in cells}) == len(cells)
    return cells


def next_probe(group, only_indices=False):
    """Select a splitting comparison, grouping equal Morse lists if desired."""
    n = len(group[0].morse)
    best = None
    for S in combinations(range(n), 4):
        for i, j in combinations(S, 2):
            parts = [set(), set()]
            for c in group:
                parts[c.probe(S, i, j)].add(c.morse if only_indices else c.label)
            cost = max(map(len, parts))
            if all(parts) and (not best or cost < best[0]):
                best = cost, S, i, j
                if cost == 1:
                    return S, i, j
    if not best:
        raise ValueError("The four-label signs do not separate this group.")
    return best[1:]


class Decoder:
    def __init__(self, cells):
        self.n = len(cells[0].morse)
        self.groups = defaultdict(list)
        for c in cells:
            self.groups[c.order()].append(c)

    def recover(self, positive, only_indices=False):
        """The callable positive(S,i,j) is the binary query in the paper."""
        key = tuple(betweenness(list(range(self.n)), lambda i, j, k: positive((i, j, k), i, j)))
        group = self.groups.get(key)
        while group:
            if only_indices and len({c.morse for c in group}) == 1:
                return group[0].morse
            if len(group) == 1:
                return group[0]
            q = next_probe(group, only_indices)
            bit = positive(*q)
            group = [c for c in group if c.probe(*q) == bit]
        raise ValueError("The supplied answers do not match a certified chart.")


def check(cells):
    n = len(cells[0].morse)
    decoder = Decoder(cells)
    costs = [0, 0]
    for c in cells:
        if n == 6:

            def colength(S):
                assert len(S) <= 4
                return (0, 0, 3, 7, 13)[len(S)]

            assert (
                e6_indices(range(6), colength, lambda S, i, j, c=c: c.probe(sorted(S), i, j))
                == c.morse
            )
        for only in (False, True):
            calls = []

            def ask(S, i, j, c=c, calls=calls):
                calls.append(len(S))
                return c.probe(S, i, j)

            got = decoder.recover(ask, only)
            assert got == (c.morse if only else c)
            costs[only] = max(costs[only], calls.count(4))
    classes = decoder.groups
    sizes = Counter(len(group) for group in classes.values())
    conflicts = sum(len({c.morse.count(0) for c in group}) > 1 for group in classes.values())
    relative = defaultdict(set)
    for c in cells:
        relative[c.determinant_signs()].add(c.morse)
    cardinality = Counter(len(v) for v in relative.values())
    assert sizes == {6: {1: 39, 2: 1}, 7: {1: 764, 2: 2}, 8: {1: 3587, 2: 233, 3: 1}}[n]
    assert conflicts == {6: 1, 7: 2, 8: 227}[n]
    assert costs == ([2, 1] if n == 8 else [1, 1])
    assert len({c.morse for c in cells}) == {6: 7, 7: 24, 8: 70}[n]
    assert (
        dict(Counter(c.morse.count(0) for c in cells))
        == {
            6: {2: 8, 3: 33},
            7: {0: 298, 1: 86, 2: 86, 3: 298},
            8: {0: 1511, 1: 410, 2: 214, 3: 410, 4: 1511},
        }[n]
    )
    assert cardinality == {6: {1: 7}, 7: {1: 14, 2: 5}, 8: {1: 7, 2: 17, 3: 7, 4: 2}}[n]
    print(
        f"E{n}  {len(cells)} real classes, {len(classes)} triple signatures, "
        f"{conflicts} with differing minimum counts, four-label costs {costs}",
        flush=True,
    )
    print(
        "Index lists",
        len({c.morse for c in cells}),
        "classes by minimum count",
        sorted(Counter(c.morse.count(0) for c in cells).items()),
        flush=True,
    )
    print("Largest groups of classes with one triple signature")
    for g in [g for g in classes.values() if len(g) == max(sizes)][:2]:
        q = next_probe(g, only_indices=True)
        print(
            [j + 1 for j in g[0].order()],
            [(c.label, c.morse, c.probe(*q)) for c in g],
            "index query",
            tuple(i + 1 for i in q[0]),
            q[1] + 1,
            q[2] + 1,
        )
    with ctx.workprec(310):
        # Check the optional fixed-target refinement on one chart per rank.
        cell = cells[0]
        point = chart(n, cell.label)
        _, _, H, M = data(n, point, list(map(arb, TARGET[:n])))
        assert signs(n, point, H, M) == (cell.morse, cell.directions, cell.triangles) + (
            (cell.fourths,) if n == 8 else ()
        )
    if n == 8:
        example = [cells[i - 1] for i in (643, 1507, 1775)]
        assert all(tuple(j + 1 for j in c.order()) == (5, 6, 3, 4, 7, 8, 1, 2) for c in example)
        assert example[0].morse == (1, 2, 0, 1, 1, 2, 1, 2)
        assert example[1].morse == example[2].morse == (0, 1, 0, 1, 0, 1, 1, 2)
        assert [c.probe((0, 1, 2, 4), 0, 2) for c in example] == [True, False, False]
        assert [c.probe((0, 1, 3, 6), 0, 1) for c in example[1:]] == [False, True]
    return costs


def chart(n, label, heights=None):
    """Enclose all normal form coefficients and positions at a fixed target inside the box.

    Inputs may be exact integers or decimal strings. Returns one certified ball
    per variable, ordered as lower P coefficients, lower A coefficients, then
    X and Y values in the order of the height labels.
    """
    if n not in POWERS or label < 1 or (heights is not None and len(heights) != n):
        raise ValueError("Use a chart number starting at 1 and the heights for one rank.")
    with ctx.workprec(310), gzip.open(SEEDS, "rt", encoding="ascii") as f:
        for line in f:
            m, *seed = line.split()
            if int(m) != n:
                continue
            label -= 1
            if label:
                continue
            ball, _, _ = certify(n, seed)
            h = [arb(x) for x in (TARGET[:n] if heights is None else heights)]
            if not all(abs(x - c) <= arb((1, POWERS[n])) for x, c in zip(h, TARGET)):
                raise ValueError("The height target must be inside the certified box.")
            center = [v.mid() for v in ball]
            for _ in range(6):
                r, J, _, _ = data(n, center, h)
                center = [(v - e).mid() for v, e in zip(center, J.solve(r).entries())]
            radius = arb((1, -150))
            tight = [x + arb(0, radius) for x in center]
            assert all(b.contains(v) for b, v in zip(ball, tight))
            r, J, _, _ = data(n, center, h)
            C = J.inv().mid()
            mat = C * data(n, tight, h)[1]
            for i in range(3 * n):
                mat[i, i] -= 1
            assert all(2 * sum(v.abs_upper() for v in row) < 1 for row in mat.tolist())
            assert all(2 * x.abs_upper() < radius for x in (C * r).entries())
            return tight
    raise ValueError("No such chart.")


def export(path, tables):
    with open(path, "w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            [
                "type",
                "chart",
                "indices in increasing height order",
                "Y order up to reversal",
                "normalized triangle signs in lexicographic order",
            ]
        )
        for n, cells in tables.items():
            for c in cells:
                writer.writerow(
                    [
                        f"E{n}",
                        c.label,
                        " ".join(map(str, c.morse)),
                        " ".join(str(i + 1) for i in c.order()),
                        " ".join("+" if i > 0 else "-" for i in c.triangles),
                    ]
                )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ranks", nargs="*", type=int)
    parser.add_argument(
        "--decisions", metavar="PATH", help="write the complete certified decision trees as JSON"
    )
    parser.add_argument("--csv", metavar="PATH", help="write all verified signatures and indices")
    parser.add_argument(
        "--chart", type=int, help="enclose the normal form at the center of one chart"
    )
    args = parser.parse_args()
    if args.chart is not None:
        if len(args.ranks) != 1 or args.csv or args.decisions:
            parser.error("Use --chart with a single rank, without --csv.")
        for u in chart(args.ranks[0], args.chart):
            print(u.str(25))
        raise SystemExit

    from exceptional_search import check_decisions, export_decisions

    tables = {}
    plans = {}
    for n in args.ranks or (6, 7, 8):
        tables[n] = atlas(n)
        check(tables[n])
        plans[n] = check_decisions(tables[n])
    if args.csv:
        export(args.csv, tables)
    if args.decisions:
        export_decisions(args.decisions, plans, tables, TARGET, POWERS)
