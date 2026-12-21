"""Verify Stokes counts directly on polynomial lines over Q.

The two input polynomials for the resultants have roots h_i and h_i+h_j.
This test uses neither labels nor a character table. It compares the final
three orders against the grid computation in pham_stokes.py.
"""
from math import comb

import sympy as sp

from pham_stokes import Grid


x, y, t, z = sp.symbols("x y t z")
ZERO = sp.Poly(0, t, domain=sp.QQ)
ONE = sp.Poly(1, t, domain=sp.QQ)


def resultant_order(first, second):
    """Order of a nonzero Sylvester determinant, via exact row operations."""
    m, n = len(first)-1, len(second)-1
    matrix = [[ZERO]*i + first + [ZERO]*(n-1-i) for i in range(n)]
    matrix += [[ZERO]*i + second + [ZERO]*(m-1-i) for i in range(m)]
    ans = 0
    while True:
        constants = sp.Matrix([[a.nth(0) for a in row] for row in matrix])
        kernel = constants.T.nullspace()
        if not kernel:
            return ans
        # Each RREF basis vector has one free unit. The other entries are
        # pivot positions before it. Replacing all free rows preserves det.
        free = [max(i for i, c in enumerate(v) if c) for v in kernel]
        for k, v in enumerate(kernel):
            assert all(v[i] == int(j == k) for j, i in enumerate(free))
            support = [(i, c) for i, c in enumerate(v) if c]
            row = []
            for j in range(n+m):
                val = sum((matrix[i][j].mul_ground(c) for i, c in support
                           if matrix[i][j]), ZERO)
                row.append(val)
            if not any(row):
                raise ValueError("Identically zero resultant")
            p = min(min(e for (e,), _ in val.terms()) for val in row if val)
            assert p > 0
            divisor = sp.Poly(t**p, t, domain=sp.QQ)
            matrix[free[k]] = [a.exquo(divisor) if a else ZERO for a in row]
            ans += p


def pair_sums(coeffs):
    """Monic polynomial of unordered pair sums, by Newton identities."""
    m = len(coeffs)-1
    powers = [ONE.mul_ground(m)]
    paired = [ONE.mul_ground(comb(m, 2))]
    result = [ONE]
    for k in range(1, comb(m, 2)+1):
        pk = -sum((coeffs[j]*powers[k-j] for j in range(1, min(m+1, k))), ZERO)
        powers.append(pk-coeffs[k].mul_ground(k) if k <= m else pk)
        q = sum(((powers[j]*powers[k-j]).mul_ground(comb(k, j))
                 for j in range(k+1)), ZERO)
        paired.append((q-powers[k].mul_ground(2**k)).quo_ground(2))
        result.append(-sum((result[k-j]*paired[j] for j in range(1, k+1)),
                           ZERO).quo_ground(k))
    return result


def derivative(coeffs):
    return [c.mul_ground(len(coeffs)-1-j) for j, c in enumerate(coeffs[:-1])]


def verify(a, b):
    if b == 1:
        f = x**(a+1)/(a+1) - t*(2*x+3*x**2/2)
        gradient = sp.diff(f, x)
    else:
        f = (x**(a+1)/(a+1) + y**(b+1)/(b+1)
             - t*(2*x+3*y+5*x**2/2+7*y**2/2+11*x*y))
        # The x derivative is linear in y for nonzero t.
        solution = (x**a-t*(2+5*x))/(11*t)
        gradient = sp.fraction(sp.cancel(sp.diff(f, y).subs(y, solution)))[0]
        f = f.subs(y, solution)
    mu = a*b
    assert sp.degree(gradient, x) == mu
    equation = sp.fraction(sp.cancel(z-f))[0]
    raw = sp.resultant(gradient, equation, x)
    values = sp.Poly(sp.cancel(raw/sp.Poly(raw, z).LC()), z, t, domain=sp.QQ)
    # Ramify t by r and remove the common height factor of order h.
    r = max(a, b)
    h = r+1
    data = [{} for _ in range(mu+1)]
    for (i, j), c in values.terms():
        d = j*r-h*(mu-i)
        assert d >= 0
        data[mu-i][(d,)] = c
    poly = [sp.Poly.from_dict(row, t, domain=sp.QQ) for row in data]
    assert poly[0] == ONE
    pairs = pair_sums(poly)

    def val(first, second):
        m, n = len(first)-1, len(second)-1
        return sp.Rational(resultant_order(first, second)+h*m*n, r)

    disc = val(poly, derivative(poly))
    mixed = val(pairs, [p.mul_ground(2**j) for j, p in enumerate(poly)])-disc
    pure = (val(pairs, derivative(pairs))-(mu-2)*disc)/2
    caustic, maxwell, predicted_mixed, predicted_pure = Grid([a, b]).compute()
    assert disc == 3*caustic + 2*maxwell
    assert mixed == predicted_mixed and pure == predicted_pure
    print(f"({a}, {b}) value discriminant {disc}, mixed {mixed}, pure {pure}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    for p, q in ((4, 1), (2, 2), (5, 1), (2, 3), (6, 1), (2, 4), (3, 3)):
        verify(p, q)
