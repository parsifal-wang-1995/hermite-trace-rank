"""Check the cyclic cover and two-test odd inverse with exact series and minors.

Families include opposite labels at height zero, two directions approaching
a flex, and the homogenizations of nonseparable plane cubics. Compute the
ordinary table from the eight actual labels before grouping into orbits.
"""

from functools import cache, cmp_to_key
from itertools import combinations, pairwise, product
from math import prod

import sympy as sp
from flint import fmpq, fmpq_poly
from odd_cubic import (
    classify,
    classify_orders,
    decode,
    from_orbits,
    plan,
    plan_orders,
    t,
)

N = 88
T = fmpq_poly([0, 1])
ONE = fmpq_poly([1])
E = tuple(range(8))
ROWS = list(combinations(E, 4))


def as_series(p):
    return fmpq_poly(
        [fmpq(int(v.p), int(v.q)) for v in reversed(sp.Poly(p, t, domain=sp.QQ).all_coeffs())]
    )


def as_expression(p):
    return sum(sp.Rational(c.p, c.q) * t**i for i, c in enumerate(p) if c)


def order(p):
    return next((i for i, c in enumerate(p) if c), N)


def sign(p):
    a = p[order(p)]
    return int(a > 0) - int(a < 0)


def measured(rows):
    @cache
    def determinant(R, C):
        if not R:
            return ONE
        i, *_ = R
        return sum(
            (
                (-1) ** k * rows[i][j] * determinant(R[1:], C[:k] + C[k + 1 :])
                for k, j in enumerate(C)
            )
        ).truncate(N)

    delta = {}
    for k in range(9):
        for S in combinations(E, k):
            delta[frozenset(S)] = min(order(determinant(R, S)) for R in combinations(E, k))
    assert max(delta.values()) < N
    return delta, determinant


def costs(table, S, shifts):
    m = [
        min(table[frozenset(T)] - sum(shifts[j] for j in T) for T in combinations(S, k))
        for k in range(len(S) + 1)
    ]
    return [b - a for a, b in pairwise(m)]


def augmented(det, table, labels, exponents):
    """Expand every maximal minor containing the proposed two-entry row."""

    def label(i):
        return i - 1 if i > 0 else 3 - i

    k, K, l, i, j = map(label, labels)
    S = (k, K, l, i, j)
    D = table[frozenset(S)]
    h, u = exponents
    value = None
    for R in ROWS:
        lhs = (det(R, (k, K, l, j)) * T**h).truncate(D)
        rhs = (det(R, (k, K, l, i)) * T**u).truncate(D)
        if not lhs and not rhs:
            continue
        if not lhs or order(lhs) != order(rhs):
            return False
        v = lhs[order(lhs)] / rhs[order(rhs)]
        if v <= 0 or lhs != rhs * v or (value is not None and value != v):
            return False
        value = v
    return True


def check(exponents, positive):
    positive.sort(key=cmp_to_key(lambda p, q: sign(p[0] - q[0])))
    h = [as_expression(p[0]) for p in positive]
    assert all(sign(p[0]) >= 0 for p in positive)
    expected = tuple(p[2] for p in positive)
    cases = [x for x in classify(h) if x.indices(expected[0])[:4] == expected]
    assert len(cases) == 1, (expected, h)
    case = cases[0]
    assert case.sheet_ramification == 1
    pts = [p[1] for p in positive]
    pts += [[-x for x in v] for v in pts]
    V = [
        [prod((v[j] ** i for j, i in enumerate(a)), start=ONE).truncate(N) for v in pts]
        for a in exponents
    ]
    table, det = measured(V)
    all_costs = {}
    for k in range(5):
        for J in combinations(range(4), k):
            C = (*J, *(i + 4 for i in J))
            labels = frozenset(i + 1 for i in J)
            all_costs[labels] = table[frozenset(C)]
            assert case.orbit(labels) == table[frozenset(C)], (case, labels, table[frozenset(C)])
    s, B, D = from_orbits(all_costs)
    assert s == case.scale
    for i in D:
        assert D[i] == case.deletion(i)
    # Independently price the 8 columns, then compare with the shifts
    # predicted by the character decomposition on all orbit unions.
    for J in list(B)[1:]:
        C = tuple(i - 1 + a for i in J for a in (0, 4))
        for shifts in [(0, 0, 0, 0), (3, -7, 11, 2), (-9, 3, 2, -3), (10, -1, -1, -3)]:
            got = costs(table, C, shifts * 2)
            base = costs(B, J, (0, *shifts))
            ev = [x + (2 * s if i else 0) for i, x in enumerate(base)]
            odd = [x + s + (2 * s if i == 3 else 0) for i, x in enumerate(base)]
            assert got == sorted(ev + odd)
    bits = []
    for i in [0, 3]:
        k, l = (1, 3) if i == 0 else (0, 1)
        I = (k, k + 4, l)
        j = 2
        S = frozenset(I + (i, j))
        assert table[S] - table[S - {i}] == D[i + 1]
        assert table[S] - table[S - {j}] == D[j + 1]
        assert table[S] + table[frozenset(I)] > table[S - {j}] + table[S - {i}]
        r = next(
            R
            for R in ROWS
            if order(det(R, I + (i,))) == table[S - {j}]
            and order(det(R, I + (j,))) == table[S - {i}]
        )
        bits.append(sign(det(r, I + (i,))) == sign(det(r, I + (j,))))
    assert decode(*bits) == expected
    rule = plan(h)

    # Work on the common splitting disk. An entry not in the original
    # powers of t has a different fractional part from every original minor.
    def extend(p):
        r = rule.ramification
        return fmpq_poly([p[i // r] if i % r == 0 else 0 for i in range(r * len(p))])

    def lift(R, C):
        return extend(det(R, C))

    shifted = {S: v * rule.ramification for S, v in table.items()}
    results = [augmented(lift, shifted, *q) for q in rule.queries()]
    picked, indices = rule.select(results)
    assert picked.name == case.name and indices[:4] == expected
    det.cache_clear()
    return case.name


def diagonal(depths, coeffs):
    chart = []
    for signs in product((-1, 1), repeat=3):
        if signs[0] > 0:
            continue
        value = -fmpq(2, 3) * sum(
            v * T ** (3 * p) * as_series(a) for a, p, v in zip(coeffs, depths, signs, strict=True)
        )
        eps = sign(value) or 1
        points = [eps * v * T**p for v, p in zip(signs, depths, strict=True)]
        chart.append((eps * value, points, sum(eps * v < 0 for v in signs)))
    return check(list(product(range(2), repeat=3)), chart)


def reciprocal_root(p):
    c = p[0].sqrt()
    h = fmpq_poly([1 / c])
    for i in range(7):
        h = (h * (3 - p * h * h) * fmpq(1, 2)).truncate(N)
    assert (p * h * h - 1).truncate(N) == 0
    return h


def conic(triple):
    x, y, z = sp.symbols("x y z")
    if triple:
        q, root, v, coef, constant = (
            1 + t**2,
            1 - t**2,
            2 * t,
            sp.Rational(9, 4),
            -sp.Rational(5, 2),
        )
    else:
        q, root, v, coef, constant = (1 + t**2) / 2, t, (1 - t**2) / 2, 18, -1
    g = coef * (x**3 / 3 - x * y**2 + q * y**2 - root**2 * x) + constant
    C = sp.cancel(g.subs({x: x / z, y: y / z}) * z**3)
    central = C.subs(t, 0)
    G = sp.groebner([central.diff(r) for r in (x, y, z)], z, x, y, domain=sp.QQ)
    lead = [m.LM().exponents for m in G.polys]
    exps = [
        w
        for w in product(range(4), repeat=3)
        if sum(w) <= 3 and all(any(i < j for i, j in zip(w, v, strict=True)) for v in lead)
    ]
    assert len(exps) == 8
    points = []
    for a, b, I in [(root, 0, 1), (-root, 0, 2), (q, v, 2), (q, -v, 2)]:
        assert all(sp.expand(g.diff(w).subs({x: a, y: b})) == 0 for w in (x, y))
        value = as_series(g.subs({x: a, y: b}))
        L = reciprocal_root(-value)
        points.append(
            (
                (fmpq(2, 3) * T**3 * L).truncate(N),
                [(L * T * as_series(c)).truncate(N) for c in (1, a, b)],
                I,
            )
        )
    return check(exps, points)


def tied_orders():
    """Every admissible pattern from four nonnegative summands, ties included."""
    numbers = {}
    ramified = set()
    for gaps in product([None, *range(1, 10)], repeat=4):
        heights = []
        h = None
        for d in gaps:
            if d is not None:
                h = min(h, d) if h else d
            heights.append(h)
        cases = classify_orders(heights, gaps[1:])
        r = heights[-1]
        m = sum(x != r for x in heights)
        lower = gaps[1] is not None
        upper = gaps[-1] is not None
        if heights[1] is None or m > 2:
            names = set()
        elif m == 0:
            names = set()
            if lower:
                names.add("Lower")
            if upper:
                names.add("Upper")
            if lower and upper:
                names.add("Both")
        elif not upper:
            names = set()
        elif heights[0] is None:
            names = {"Zero"}
        else:
            names = {"Upper", "Both"} if lower else {"Upper"}
        assert {p.name for p in cases} == names
        if names:
            scheme = plan_orders(heights, gaps[1:])
            assert len(scheme.tests) <= 2
            assert len(scheme.outcomes) == (2 if "Zero" in names else len(names))
            if gaps[2] is None:
                assert all(x[0][0] in (1, 4) for x in scheme.queries())
            for two in combinations(names, 2):
                assert len(plan_orders(heights, gaps[1:], two).tests) == 1
        numbers[len(names)] = numbers.get(len(names), 0) + 1
        for p in cases:
            assert p.sheet_ramification % p.potential_ramification == 12 % p.sheet_ramification == 0
            ramified.add(p.potential_ramification)
            for i in (1, 2):
                indices = p.indices(i)
                assert decode(indices[0] == 1, indices[3] == 3) == indices[:4]
            assert all((p.sheet_ramification * p.deletion(i)).denominator == 1 for i in range(1, 5))
    assert set(numbers) == {0, 1, 2, 3} and 12 in ramified
    assert [
        (v.name, v.potential_ramification) for v in classify([t**6, t**6 + t**7, t**3, 2 * t**3])
    ] == [("Upper", 1), ("Both", 3)]
    a = classify([0, t**3, t**3, t**3 + t**5])
    assert (a[0].potential_ramification, a[0].sheet_ramification) == (1, 2)
    for invalid in [
        lambda: classify([t, t, t, t**2]),
        lambda: classify_orders([1] * 4, [None, 2, 0]),
        lambda: classify_orders([1, 3, 4, 5], [3, 4, 5]),
    ]:
        try:
            invalid()
        except ValueError:
            pass
        else:
            raise AssertionError("bad orders")
    print("Number of classes on 10000 order patterns", dict(sorted(numbers.items())))


def nonic():
    """The rational eight-height instance and the separate central moduli."""
    x, y, z, c = sp.symbols("x y z c")
    A = -sp.Rational(9, 2)
    B = -sp.Rational(16, 3)
    g = -1 + A * (x**3 / 3 - x**2 / 2) + B * (y**3 / 3 - y**2 / 2) + c * x * y * (x + y - 1)
    J, K, M = (24 - c**2, A * (2 * c - B) - c**2, B * (2 * c - A) - c**2)
    D = J * K + J * M + K * M
    H = sp.hessian(g, (x, y)).det()
    assert sp.cancel(sp.discriminant(A / 3 * x**3 + c * x**2 + c * x + B / 3, x) - D / 3) == 0
    points = [(0, 0), (1, 0), (0, 1), (J * M / D, J * K / D)]
    for (u, v), det in zip(points, [J, K, M, -J * K * M / D], strict=True):
        for p in [g.diff(x), g.diff(y), H - det]:
            assert sp.cancel(p.subs({x: u, y: v})) == 0
    values = [g.subs({x: u, y: v}) for u, v in points]
    assert values[:3] == [-1, -sp.Rational(1, 4), -sp.Rational(1, 9)]
    P = sp.Poly(sp.cancel(300 * D**2 * (values[-1] + sp.Rational(1, 25))), c, domain=sp.ZZ)
    assert P.all_coeffs() == [
        -100,
        -4067,
        -67968,
        -600000,
        -2916864,
        -6675840,
        1990656,
        47775744,
        99532800,
        67571712,
    ]
    assert P.count_roots(-sp.oo, sp.oo) == 3

    def pm(x):
        return int(sp.sign(x))

    for a, ends, I in [(-12, 1, (2, 2, 2, 3)), (-2, -1, (1, 2, 2, 3)), (2, 1, (1, 2, 2, 2))]:
        assert pm(P(a)) == ends == -pm(P(a + 1))
        for p in (J, K, M, D):
            assert not sp.Poly(p, c).count_roots(a, a + 1)
        dets = [pm(p.subs(c, a)) for p in (J, K, M, -J * K * M / D)]
        assert dets == [(-1) ** (i - 1) for i in I]  # the radial direction is negative
        assert decode(dets[0] != dets[2], dets[3] != dets[2]) == I
    signed = [-K * M, -M * J / 2, -J * K / 3, D / 5]
    for eps in product([-1, 1], repeat=4):
        r = sp.Poly(sum(i * p for i, p in zip(eps, signed, strict=True)), c, domain=sp.QQ)
        assert r.degree() == 4 and r.gcd(P).degree() == 0
    for p in [11, 17]:
        f = P.set_modulus(p)
        X = sp.Poly(c, c, modulus=p)
        r = X
        assert f.degree() == 9 and f.gcd(f.diff()).degree() == 0
        for _ in range(4 if p == 11 else 1):
            r = (r**p) % f
            assert f.gcd(r - X) == (X + 1 if p == 11 else X**0)
    C = sp.cancel(z**3 * g.subs({x: x / z, y: y / z}))
    H = sp.hessian(C, (x, y, z)).det()
    HH = sp.hessian(H, (x, y, z)).det()
    alpha = 48 * ((c + 2) * (c + 4) * (c + 6) * (c + 12)) ** 2
    beta = -16 * (c**6 + 36 * c**5 + 498 * c**4 + 3408 * c**3 + 12096 * c**2 + 20736 * c + 12672)
    assert sp.expand(HH - alpha * C - beta * H) == 0
    minor = sp.Matrix([[sp.expand(f).coeff(v, 3) for v in (x, z)] for f in (C, H)]).det()
    assert sp.expand(minor + 18 * c**2 + 81 * c / 2 - 216) == 0

    def mod17(y):
        return sp.Poly(y, c, modulus=17)

    assert f == P.set_modulus(17)
    R = (mod17(beta) ** 4 * sp.invert(mod17(alpha) ** 3, f)) % f
    rows = []
    q = mod17(1)
    for _ in range(9):
        rows.append([int(q.nth(i)) % 17 for i in range(9)])
        q = q * R % f
    assert rows[1] == [15, 3, 5, 7, 9, 12, 11, 15, 8] and sp.Matrix(rows).det() % 17 == 13
    print("Verified the degree-nine inverse, real intervals, signed sums and central invariants.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    tied_orders()
    nonic()
    print("Binary", conic(True), conic(False))
    for d in [(1, 1, 1), (1, 1, 2), (1, 2, 3), (1, 2, 2), (2, 1, 3)]:
        for a in [(1, 2, 4), (1, 2, 3), (2, 3, 4), (1, 1, 1), (1 + t**4, 1, 2), (1 + t**2, 1, 2)]:
            print(d, a, diagonal(d, a))
