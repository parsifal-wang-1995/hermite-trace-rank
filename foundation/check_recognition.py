"""Independent first jets, mixed partials and signed pole tests in Part XVII."""

from itertools import combinations, product
from math import ceil, log2

import sympy as sp
from flint import ctx, fmpq, fmpq_mat, fmpq_series
from recognition import order, profile, reciprocal_exponent, recognize, signed_gap


def monomials(n, polynomial):
    p = (n - 2) // 2
    if polynomial:
        if n % 2:
            return [(i, 0, j) for i in range(p + 1) for j in range(2)] + [(0, 1, 0)]
        return [(i, j) for i in range(p + 1) for j in range(2)]
    return [(i, 0) for i in range(n - 1)] + [(0, 1)]


def reciprocal(n, a, constants, increments):
    t = fmpq_series([0, 1])
    b = profile(n, a)[-1] // 2
    v = [fmpq_series([k]) for k in constants]
    for i, level, coefficient in increments:
        v[i] += coefficient * t**level
    x = [t**a / z for z in v]
    y = [t**b * z for z in v]
    v1 = order(sum(v))
    v3 = order(sum(x * y * z for x, y, z in combinations(v, 3)))
    e = reciprocal_exponent(n, a, v1, v3)
    assert recognize((x, y), monomials(n, False), a) == (e == (n - 1) * a, e)
    return e


def polynomial(n, a, changing):
    t = fmpq_series([0, 1])
    p = (n - 2) // 2
    b = profile(n, a)[-1] // 2
    u = range(1, n + 1)
    x = [t**a * i for i in u]

    # For odd n these have x^(p+1)=t^(a/2)y+t z and xy=t^(a/2)z
    # in the moving example. In even rank x^(p+1)=(t^a+t x+x^2)y.
    def denominator(i):
        extra = 0 if n % 2 else t**a * i * i
        return 1 + t * i + extra if changing else fmpq_series([1])

    y = [t**b * i ** (p + 1) / denominator(i) for i in u]
    coords = (x, y)
    if n % 2:
        z = [t ** (a * (p + 1)) * i ** (p + 2) / denominator(i) for i in u]
        coords += (z,)
    e = (n - 1) * a + min(a, b - a)
    assert recognize(coords, monomials(n, True), a) == (False, e)
    return e


def negative_check():
    # The displayed monomials have independent leading rows but xy is
    # outside their integral span. An unchecked basis gives a wrong answer.
    ctx.cap = 50
    t = fmpq_series([0, 1])
    u = range(1, 6)
    x = [t**4 * i for i in u]
    y = [t**6 * (i**2 + t * i**3) for i in u]
    z = [t**8 * i**3 for i in u]
    try:
        recognize((x, y, z), monomials(5, True), 4)
    except ValueError as e:
        assert "not closed" in str(e)
    else:
        raise AssertionError("A lattice failing closure was accepted.")


def check_arcs():
    cases = 0
    for n in range(5, 11):
        a = 2
        ctx.cap = 3 * n * a + 3
        roots = [*range(1, n), -n * (n - 1) // 2]
        for level in (0, 1, 2, None):
            reciprocal(n, a, roots, [] if level is None else [(0, level, 12)])
            cases += 1
        for varying in (True, False):
            polynomial(n, a, varying)
            cases += 1
    # In the first family H_3 is a unit. In the second it vanishes at zero.
    for a in (4, 6):
        ctx.cap = 12 * a + 3
        for roots in ([1, 2, 3, 4, -10], [1, 5, 9, -7, -8]):
            for l in range(1, a + 1):
                for correction in ([], [(1, 1, 1), (2, 1, -1)]):
                    e = reciprocal(5, a, roots, [(0, l, 1), *correction])
                    if l == a // 2 and not correction:
                        assert (e == 4 * a) == (roots[1] == 2)
                    cases += 1
        for varying in (True, False):
            polynomial(5, a, varying)
            cases += 1
    for n, a in [(6, 1), (8, 1), (7, 4), (6, 4)]:
        ctx.cap = 3 * n * a + 3
        roots = [*range(1, n), -n * (n - 1) // 2]
        for l in range(a + 1):
            assert reciprocal(n, a, roots, [(0, l, 12)]) == n * a - l
            cases += 1
        polynomial(n, a, True)
        cases += 1
    negative_check()
    return cases


def verify_potential():
    x, y, B, C, g, p = sp.symbols("x y B C gamma phi")
    coeff = sp.symbols("d0:11")
    D = sum(z * x**j for j, z in enumerate(coeff))
    G = x * y - C
    L = y**2 + B * y + D
    # alpha=1, with the scalar condition substituted at the end.
    W = g * (D - coeff[0] - coeff[1] * x) - p * B * x * x / 2
    F = (x + p * x**2 / 2) * (y * y + B * y) - 2 * C * y + sp.integrate((1 + p * x) * D, x)
    F += g * (y**3 / 3 + B * y * y / 2 + coeff[0] * y) + W * y - C * sp.integrate(W.diff(x) / x, x)
    assert (F.diff(x) - (1 + p * x) * L - W.diff(x) * G / x).expand() == 0
    defect = F.diff(y) - g * L - (2 + p * x) * G
    assert (defect - (B + p * C - g * coeff[1]) * x).expand() == 0


def bit(n, gap, polynomial):
    u = [fmpq(2 * i - 2 * gap + 1) for i in range(n)]
    calls = []

    def positive(J, i, j):
        calls.append((i, j))

        def minor(k):
            cols = [*sorted(J), k]
            rows = [[u[a] ** d for a in cols] for d in range(n // 2)]
            rows.append([u[a] ** (n // 2 if polynomial else -1) for a in cols])
            return fmpq_mat(rows).det()

        return minor(i) * minor(j) > 0

    assert signed_gap(range(n), positive) == (0 if polynomial or gap == n else gap)
    return len(calls)


def check_signs():
    count = 0
    for n in range(5, 26):
        costs = [bit(n, j, p) for j, p in product(range(n + 1), [False, True])]
        assert max(costs) == ceil(log2(n))
        count += len(costs)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    verify_potential()
    print("Both gradient equations verified symbolically.")
    print(
        check_arcs(), "first-jet inverses by rational series elimination. Invalid basis rejected."
    )
    print(check_signs(), "ordered pole and polynomial examples by signed minors.")
