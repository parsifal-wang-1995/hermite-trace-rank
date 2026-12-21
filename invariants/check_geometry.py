"""Exact checks for Symmetries of real root counts and One normal or two?"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import sympy as sp

from check_invariants import check

x, y, t = sp.symbols("x y t")


def bit(mask, i):
    return (mask >> i) & 1


def binary_system(rows, pairs, signs):
    """Exhaust the sign vectors of the variables for a binomial cell."""
    return sum(
        all(
            (
                sum(a * b for a, b in zip(row, v, strict=True))
                + bit(signs, i)
                + bit(signs, j)
            )
            % 2
            for row, (i, j) in zip(rows, pairs, strict=True)
        )
        for v in product((0, 1), repeat=len(rows))
    )


def character_set(rows, pairs):
    """P^T ker E^T, represented as binary masks on the coefficient slots."""
    out = set()
    for f in product((0, 1), repeat=len(rows)):
        if all(
            sum(a * b for a, b in zip(col, f, strict=True)) % 2 == 0
            for col in zip(*rows, strict=True)
        ):
            out.add(
                sum(
                    (1 << i) + (1 << j)
                    for flag, (i, j) in zip(f, pairs, strict=True)
                    if flag
                )
            )
    return out


def character_value(mask, sign):
    return (-1) ** (mask.bit_count() // 2 + (mask & sign).bit_count())


def verify_cell(rows, pairs, slots):
    characters = character_set(rows, pairs)
    direct = [binary_system(rows, pairs, s) for s in range(2**slots)]
    predicted = [
        sum(character_value(m, s) for m in characters) for s in range(2**slots)
    ]
    check(direct, predicted, "binomial Fourier expansion")
    return direct, characters


def bilinear():
    print("1. All fine limits can miss a real change")
    points = ((0, 0), (1, 0), (0, 1), (1, 1))
    flip = (1 << 0) + (1 << 3)
    tested = 0
    for u, v in product(combinations(range(4), 2), repeat=2):
        rows = [
            tuple(b - a for a, b in zip(points[i], points[j], strict=True))
            for i, j in (u, v)
        ]
        if not sp.Matrix(rows).det():
            continue
        values, characters = verify_cell(rows, [u, (v[0] + 4, v[1] + 4)], 8)
        check(
            all((m & flip).bit_count() % 2 == 0 for m in characters),
            True,
            "sign criterion",
        )
        check(values, [values[s ^ flip] for s in range(256)], "cell symmetry")
        tested += 1
    print(f"  {tested} independent segment pairs, 256 coefficient signs per pair")
    g = 1 + 4 * x - 2 * y + 3 * x * y
    examples = [
        (1 + x + y + 2 * x * y, -35, 0),
        (-1 + x + y - 2 * x * y, 5, 2),
    ]
    for f, discr, count in examples:
        r = sp.Poly(sp.resultant(f, g, y), x)
        check(r.discriminant(), discr, "discriminant")
        check(r.count_roots(-sp.oo, sp.oo), count, "real solutions")
        removed = sp.Poly(x * f.diff(y) * g.diff(y) * f.subs(y, 0), x)
        check(r.gcd(removed).degree(), 0, "no spurious zeros")
        print(f"  Eliminant {r.as_expr()}, discriminant {discr}, real roots {count}")


def correlated():
    print("2. Correlated orientations and the no-cancellation test")
    # Slots in order 1, x^2 for the first equation, 1,y^3,y^4 for the second.
    cells = [
        ([(2, 0), (0, 1)], [(0, 1), (3, 4)]),
        ([(2, 0), (0, 3)], [(0, 1), (2, 3)]),
    ]
    counts, characters = zip(*(verify_cell(*C, 5) for C in cells), strict=True)
    frequency = Counter(mask for group in characters for mask in group)
    full = [a + b for a, b in zip(*counts, strict=True)]
    h = (1 << 0) + (1 << 2)
    for b in range(32):
        invariant = all(full[s] == full[s ^ b] for s in range(32))
        check(
            invariant,
            all((b & m).bit_count() % 2 == 0 for m in frequency),
            "stabilizer",
        )
    signs = [[(row[s] - row[s ^ h]) // 2 for row in counts] for s in range(32)]
    check({tuple(v) for v in signs}, {(-1, -1), (1, 1)}, "lengths 2 and 6")
    ms = Fraction(sum((full[s] - full[s ^ h]) ** 2 for s in range(32)), 32)
    check(
        ms,
        4 * sum(n * n for m, n in frequency.items() if (h & m).bit_count() % 2),
        "variance",
    )
    check(ms, 16, "correlated jumps")
    print("  Imbalances (b2,b6) = (+1,+1) or (-1,-1), mean square jump 16")


def finite_counts():
    print("3. Good coefficients over finite fields")
    # Supports (0,1,2) and (0,2,4). Each direction in coefficient
    # space has p-1 scalar multiples, so make the leading coefficient one.
    for p in (5, 7, 13, 23, 47):
        s = 0
        for b, c in product(range(1, p), repeat=2):
            if (b * b - 4 * c) % p == 0:
                continue
            a = sum((i**2 + b * i + c) % p == 0 for i in range(1, p))
            d = sum((i**4 + b * i * i + c) % p == 0 for i in range(1, p))
            s += (a - d) ** 2
        # Unordered pairs of distinct nonzero roots of the same quadratic
        # character contribute 4, except opposite pairs excluded by b=0.
        m = (p - 1) // 2
        check(
            s, 4 * (m * (m - 1) - (m if p % 4 == 1 else 0)), "generic count comparison"
        )
        print(
            f"  p={p:2}, good-fiber mean square normalized over all c = {Fraction((p - 1) * s, p**3)}"
        )
    # Fourier support over F_5 from actual counts, including zero coefficients.
    p = 5
    for exponents in [(0, 1, 2), (0, 2, 4)]:
        images = Counter(tuple(pow(v, i, p) for i in exponents) for v in range(1, p))

        def dot(a, b):
            return sum(i * j for i, j in zip(a, b, strict=True)) % 5

        counts = {
            c: sum(1 for v in images.elements() if not dot(c, v))
            for c in product(range(p), repeat=3)
        }
        for a, b in product(range(p), repeat=2):
            freq = (1, a, b)
            numbers = Counter()
            for c, n in counts.items():
                numbers[dot(c, freq)] += n
            check(len({numbers[j] for j in range(1, p)}), 1, "Fourier cancellation")
            check(
                numbers[0] - numbers[1],
                p**2 * images[freq],
                "image by Fourier transform",
            )
    print("  Exact Fourier coefficients recover both labeled image subgroups at 5")
    for a in (1, 16):
        degrees = [
            sp.degree(g, x) for g, m in sp.factor_list(x**8 - a)[1] for _ in range(m)
        ]
        check(len(degrees), 4, "rational aligned factors")
        check(sum(w == 1 for w in degrees), 2 if a == 1 else 0, "rational rescalings")
    print(
        "  x^8=1 and x^8=16 have 4 rational field factors each, rational roots 2 and 0"
    )


def check_eliminations(p, s, degree, exclude_x, exclude_y):
    for var, other, exclude in [(x, y, exclude_x), (y, x, exclude_y)]:
        elim = sp.Poly(sp.resultant(p, s, other), var)
        check(elim.degree(), degree, "elimination degree")
        check(elim.gcd(elim.diff()).degree(), 0, "simple roots")
        check(elim.gcd(sp.Poly(exclude, var)).degree(), 0, "open-set exclusions")
        # A simultaneous drop of both degrees in the eliminated
        # variable could otherwise create a root at infinity.
        top = [sp.Poly(sp.Poly(h, other).LC(), var) for h in [p, s]]
        check(elim.gcd(top[0]).gcd(top[1]).degree(), 0, "leading terms")


def independent_normals():
    print("4. Independent normals")
    P = [2 + 3 * t, 3 + 5 * t, 5 + 2 * t, 7 - 3 * t]
    S = [3 + 5 * t, 5 - 7 * t, 2 + 3 * t, 7 + 2 * t]

    def det(u, v):
        return sp.expand(u.subs(t, 0) * v.diff(t) - v.subs(t, 0) * u.diff(t))

    p = det((1 - x**2) * P[0] - 2 * x**2 * P[2], (1 - y**3) * P[1] - 3 * y**3 * P[3])
    s = det(
        S[0] - 2 * x * S[2] + x - 2 * x**3,
        S[1] - 3 * y**2 * S[3] - y + 3 * y**2 - 3 * y**5,
    )
    exclude_x = x * (1 - x**2) * (3 - 7 * x**2) * (5 - 6 * x)
    exclude_y = y * (1 - y**3) * (5 + 4 * y**3) * (-7 - 6 * y**2)
    check_eliminations(p, s, 19, exclude_x, exclude_y)
    print("  Unrestricted lines give 19 simple affine solutions, no extraneous roots")
    g = 3 * (2 * x**3 - x + 2 * x * 2) + 5 * (5 * y**5 + y + (7 - 1) * 3 * y**2) - 7
    for h, rhs, count in [(1, 7, 19), (0, 7, 10)]:
        a = (
            2 * x**2 * (1 + h * y**3)
            + 3 * y**3 * (1 + h * x**2)
            - rhs * (1 + h * x**2) * (1 + h * y**3)
        )
        check_eliminations(sp.expand(a), g, count, x * (x**4 - 1), y * (y**6 - 1))
        print(f"  Restricted slice h={h}, simple affine count {count}")


def shared_normal():
    print("5. Shared normal on a cone")
    X = sp.Matrix([1, t, 1 - t**2])
    Y = sp.Matrix([-1 - t**2, 2 * t, 1])
    check(sp.expand(X.dot(Y)), 0, "radial")
    check(sp.expand(X.diff(t).dot(Y)), 0, "tangent")
    dual = sp.cancel((Y[1] / Y[0]) ** 2 + 4 * (Y[2] / Y[0]) * (Y[2] / Y[0] + 1))
    check(dual, 0, "dual chart")
    mat = sp.Matrix([[1, 2, 3], [4, 5, 2]])
    rhs = sp.Matrix([3, 5])
    U, V = mat * X, mat * Y
    D = sp.expand(sp.Matrix.hstack(U, V).det())
    A = sp.expand(sp.Matrix.hstack(rhs, V).det())
    B = sp.expand(sp.Matrix.hstack(U, rhs).det())
    check(
        sp.expand(D - mat[0, :].T.cross(mat[1, :].T).dot(X.cross(Y))),
        0,
        "cross product",
    )
    P = X.multiply_elementwise(Y)
    F = sp.expand(A * B * sp.Matrix([1, 2, 4]).dot(P) - 7 * D**2)
    for f, d, bad in [(D, 4, t * (t * t - 1)), (F, 8, D * A * B * t * (t * t - 1))]:
        g = sp.Poly(f, t)
        check(g.degree(), d, "cone degree")
        check(g.gcd(sp.Poly(bad, t) * g.diff()).degree(), 0, "regular conormal pairs")
    # p1=4, p2=3 require a*b*(2*t^2,1-t^2)=(4,3). One
    # condition on s yields a quadratic for a at each t.
    h = sp.Poly(5 * t**2 - 2, t)
    L = sp.Matrix([3, 1, 2])
    discr = 7**2 - 4 * 5 * L.dot(X) * L.dot(Y)
    check(h.gcd(sp.Poly(discr * L.dot(X) * L.dot(Y), t)).degree(), 0, "last quadratic")
    print("  Cone multidegrees (4,8,4,0), dual chart identity verified")


if __name__ == "__main__":
    bilinear()
    correlated()
    finite_counts()
    independent_normals()
    shared_normal()
    print("All geometry checks passed.")
