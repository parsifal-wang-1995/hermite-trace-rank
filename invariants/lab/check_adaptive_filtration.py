"""Drive the counter from exact minimal polynomials, with an independent oracle.

For one, two or three branches the forward oracle lists possible faces of
the support function. It accepts a value only after an exact optimality
check. The decoder is independent of this search and is not given the
square roots, their count, branch prices, minor orders or a matrix.
"""

from itertools import combinations, product
from math import comb, lcm

from adaptive_filtration import (
    BranchDesign,
    Filtration,
    RoundedPair,
    dot,
    radicands,
    root_floor,
)
from branch_filtrations import hilbert, orders, u, vector_rows
from flint import fmpq as F
from flint import fmpq_mat, fmpq_poly


def minimal(rads):
    """At each step multiply f(x+sqrt(r)) by f(x-sqrt(r))."""
    f = fmpq_poly([0, 1])
    for a in rads:
        even, odd = fmpq_poly(), fmpq_poly()
        for j in range(f.degree() + 1):
            for h in range(j + 1):
                g = odd if h % 2 else even
                g[j - h] += f[j] * comb(j, h) * a ** (h // 2)
        f = even**2 - a * odd**2
    return f.coeffs()


def nonpositive(c, y2):
    """Sign of the sum of c_i sqrt(y2_i) for at most three coordinates."""
    pos = [t * t * y for t, y in zip(c, y2, strict=True) if t > 0]
    neg = [t * t * y for t, y in zip(c, y2, strict=True) if t < 0]
    if not pos:
        return True
    if not neg:
        return False
    if len(pos) == len(neg):
        return pos[0] <= neg[0]
    if len(pos) > 1:
        gap = neg[0] - sum(pos)
        return gap >= 0 and gap * gap >= 4 * pos[0] * pos[1]
    gap = pos[0] - sum(neg)
    return gap <= 0 or gap * gap <= 4 * neg[0] * neg[1]


def increments(design, delta):
    # All price-realizable pivot orders. A strict price choice on
    # different branches gives difference constraints with negative cycles.
    labels = [i for i, e in enumerate(design.e) for j in range(e)]
    r = design.r
    n = design.n
    low = -10 * (design.P + 1)

    def visit(mask, expos, bounds):
        if mask == (1 << n) - 1:
            yield tuple(tuple(sorted(v)) for v in expos)
            return
        rates = {}
        for i, b in enumerate(labels):
            if mask >> i & 1:
                continue
            d = delta[mask | 1 << i] - delta[mask]
            if b not in rates or rates[b][0] > d:
                rates[b] = (d, i)
        for b, (d, i) in rates.items():
            B = [list(row) for row in bounds]
            for a, (h, _) in rates.items():
                if a != b:
                    B[b][a] = max(B[b][a], d - h)
            if any(B[v][w] + B[w][v] >= 0 for v, w in combinations(range(r), 2)):
                continue
            if r == 3 and (B[0][1] + B[1][2] + B[2][0] >= 0 or B[0][2] + B[2][1] + B[1][0] >= 0):
                continue
            expos[b].append(d)
            yield from visit(mask | 1 << i, expos, B)
            expos[b].pop()

    return sorted(set(visit(0, [[] for _ in range(r)], [[low] * r for _ in range(r)])))


class Forward:
    def __init__(self, design, delta):
        r = design.r
        assert r <= 3
        self.d = design
        X = increments(design, delta)
        self.forms = [tuple(sum(design.power(h) for h in group) for group in a) for a in X]
        self.segments = []
        self.polygons = {}
        # At a vertex of an exposed polygon take two incident edges.
        for a in self.forms:
            pairs = []
            for b in self.forms:
                idx = [i for i in range(r) if a[i] != b[i]]
                if len(idx) != 2:
                    continue
                i, j = idx
                rho = (a[j] - b[j]) / (b[i] - a[i])
                if rho <= 0:
                    continue
                pairs.append((i, j, rho))
                if a < b:
                    self.segments.append((a, b, i, j, rho))
            if r != 3:
                continue
            for (i, j, p), (k, l, q) in combinations(set(pairs), 2):
                if (i, j) == (k, l):
                    continue
                ray = [F(1)] * 3
                ray[i] = p
                if k == j:
                    ray[l] = 1 / q
                elif l == j:
                    ray[k] = q
                elif k == i:
                    ray[l] = p / q
                elif l == i:
                    ray[k] = p * q
                else:
                    raise AssertionError
                y = tuple(t / ray[0] for t in ray)
                if y in self.polygons:
                    continue
                best = dot(y, a)
                face = [v for v in self.forms if dot(y, v) == best]
                if len(face) < 3 or any(dot(y, v) > best for v in self.forms):
                    continue
                # In a positive exposed face affine and linear independence agree.
                inv = []
                for tri in combinations(face, 3):
                    G = fmpq_mat([list(t) for t in tri]).transpose()
                    if G.det():
                        inv.append(G.inv())
                if inv:
                    self.polygons[y] = best, inv

    def supports(self, a, y2):
        return all(nonpositive([h - k for h, k in zip(b, a, strict=True)], y2) for b in self.forms)

    def __call__(self, counts):
        d = [F(i * j) for i, j in zip(counts, self.d.e, strict=True)]
        for a in self.forms:
            y2 = [t / w for t, w in zip(d, a, strict=True)]
            if self.supports(a, y2):
                return minimal([w * t for w, t in zip(a, d, strict=True)])
        for a, b, i, j, rho in self.segments:
            height = a[i] * rho + a[j]
            cost = d[i] / rho + d[j]
            y2 = [t / w for t, w in zip(d, a, strict=True)]
            y2[i], y2[j] = rho * rho * cost / height, cost / height
            ai = d[i] / y2[i]
            if not a[i] <= ai <= b[i]:
                continue
            if self.supports(a, y2):
                return minimal(
                    [height * cost]
                    + [t * w for k, (t, w) in enumerate(zip(d, a, strict=True)) if k not in [i, j]]
                )
        for y, (height, inv) in self.polygons.items():
            cost = sum(t / v for t, v in zip(d, y, strict=True))
            b = fmpq_mat(3, 1, [t * height / (v * v * cost) for t, v in zip(d, y, strict=True)])
            if any(min((mat * b).entries()) >= 0 for mat in inv):
                return minimal([height * cost])
        raise AssertionError("No supporting combination found.")


def check(e, rows):
    delta = orders(e, rows, False)
    L = lcm(*e)
    D = (delta[(1 << sum(e)) - 1] - sum(L * (z - 1) // 2 for z in e)) // L
    d = BranchDesign(e, D)
    oracle = Forward(d, delta)
    print("Start", e, D, len(oracle.forms), len(oracle.segments), len(oracle.polygons), flush=True)
    reader = Filtration(d, oracle).learn()
    assert set(reader.slopes) == set(oracle.forms)
    print(
        "calls",
        reader.calls,
        "groups",
        reader.groups,
        "longest",
        max(s for _, s in reader.evidence),
        flush=True,
    )
    vectors = vector_rows(rows)
    tested = 0
    for ell in product(*(range(2 * z + 2) for z in e)):
        assert reader.hilbert(ell) == hilbert(e, vectors, ell)
        tested += 1
    print(tested, "checked")
    return reader


def check_rounded():
    e = (2, 2)
    A = [(1, 1), (u**3, u**2), (0, u**3), (u**4, 0)]
    d = RoundedPair(e, 4, 32)
    outputs = []
    for rows in [A, [(b, a) for a, b in A]]:
        forward = Forward(d, orders(e, rows, False))

        def oracle(c, forward=forward):
            # Round only the scalar to fixed point, then discard all
            # algebraic information before calling the decoder.
            terms = radicands(forward(c))
            return (sum(root_floor(t, d.bits + 4) for t in terms) + 8) >> 4

        reader = Filtration(d, oracle).learn()
        assert set(reader.slopes) == set(forward.forms)
        outputs.append(reader.hilbert((3, 4)))
        print("Fixed point", d.bits, len(d.candidates), reader.calls, reader.groups)
    assert outputs == [4, 3], outputs


def pair(plus=True, depth=(1, 2, 5)):
    e = (2, 2, 3)
    base = (2 * depth[0], 2 * depth[1], 3 * depth[2] + 1)
    rows = [(1, 1, 1)]
    for k in range(3):
        slopes = [j**k for j in range(1, 7)]
        if not plus:
            slopes[2] = slopes[0] + slopes[1]
        rows.append(
            tuple(slopes[j] * u**g + slopes[j + 3] * u ** (g + 1) for j, g in enumerate(base))
        )
    for j in (3, 4, 5) if plus else (2, 4, 5):
        rows.append(
            tuple(u ** (g + (j // 3) + e[i]) if j % 3 == i else 0 for i, g in enumerate(base))
        )
    return e, rows


def check_four():
    # A = O 1 + t B on four unramified branches. Minimize
    # q sum y_i + (1-q) max y_i + sum c_i/y_i by a shared upper bound.
    d = BranchDesign((1, 1, 1, 1), 3)

    def oracle(c):
        q = d.q
        order = sorted(c, reverse=True)
        for k in range(1, 5):
            a = sum(order[:k])
            b = 1 + (k - 1) * q
            if k == 4 or order[k] * b <= a * q:
                break
        return minimal([a * b] + [q * t for t in order[k:]])

    reader = Filtration(d, oracle).learn()
    assert len(reader.slopes) == 4
    for ell in product(range(3), repeat=4):
        assert reader.hilbert(ell) == int(any(ell)) + sum(max(0, x - 1) for x in ell)
    print("Four branches", reader.calls, "calls", len(reader.groups), "partitions")


def hidden():
    examples = [pair(v) for v in (True, False)]
    prices = [orders(e, rows, False) for e, rows in examples]
    # Compare every unpriced Smith list of a union of branches via
    # minimum determinantal orders for each subset size.
    for m in range(1, 8):
        mask = sum(v for j, v in enumerate((3, 12, 112)) if m >> j & 1)
        for size in range(mask.bit_count() + 1):
            values = [
                min(x for S, x in table.items() if S & mask == S and S.bit_count() == size)
                for table in prices
            ]
            assert values[0] == values[1]
    for (e, rows), expected in zip(examples, (9, 8), strict=True):
        assert hilbert(e, vector_rows(rows), (3, 5, 17)) == expected
        reader = check(e, rows)
        assert reader.hilbert((3, 5, 17)) == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check((1, 1, 1), [(1, 1, 1), (u**5, 0, 0), (0, u**2, 0)])
    check((2, 1, 1), [(1, 1, 1), (u**3, 0, u), (0, u**2, 0), (u**4, 0, 0)])
    check_four()
    check_rounded()
    hidden()
