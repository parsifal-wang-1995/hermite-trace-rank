"""Read the real X_(9+k) and J_(10+k) modulus from two multiplication matrices.

The decoder assumes the series membership in the reconstruction theorem.
It receives two centered local generators in arbitrary coordinates, the
unit and the centered function class. The tests construct an independent
presentation by Groebner reduction of the derivatives, add nonlinear
terms to both generators, then change the vector space basis.
"""
from itertools import product

from sympy import Matrix, Poly, QQ, Rational, eye, gcd, groebner, sign, symbols, zeros

x, y = symbols("x y")


def independent(matrices, unit):
    if not matrices:
        return []
    basis = Matrix.hstack(*(m*unit for m in matrices)).rref()[1]
    return [matrices[i] for i in basis]


def read_mark(left, right, unit, mark):
    """Return p, k, b, c, sign(d), |d|^m using only rational arithmetic."""
    size = len(unit)
    assert left*right == right*left
    # All words up to the length bound span the local algebra.
    levels = [[eye(size)]]
    for _ in range(size):
        level = independent([g*w for w in levels[-1] for g in (left, right)], unit)
        levels.append(level)
        if not level:
            break
    assert not levels[-1]
    n = len(levels)-2
    powers = {n+1: []}
    for j in range(n, -1, -1):
        powers[j] = independent(levels[j]+powers[j+1], unit)
    assert len(powers[0]) == size and len(powers[2]) == size-3

    def columns(j):
        return Matrix.hstack(zeros(size, 0), *(a*unit for a in powers[j]))

    def relations(j):
        words = [left**(j-i)*right**i for i in range(j+1)]
        mat = Matrix.hstack(*(w*unit for w in words), columns(j+1))
        return [Poly(sum(v[i]*x**(j-i)*y**i for i in range(j+1)), x, y, domain=QQ)
                for v in mat.nullspace()]

    def ratio(v, w, j):
        # Coefficient of w modulo m^j, with independent check of membership.
        matrix = Matrix.hstack(w, columns(j))
        solution, free = matrix.gauss_jordan_solve(v)
        assert not free.rows and matrix*solution == v
        return solution[0]

    quad = relations(2)
    if quad:
        p, m, ell = 3, 6, 5
        line = quad[0].sqf_part()
    else:
        p, m, ell = 4, 4, 4
        first, second = relations(3)
        line = gcd(first, second)
    assert line.total_degree() == 1
    k = n-m
    assert k >= 1 and size == n+p+1
    ux, uy = [line.coeff_monomial(z) for z in (x, y)]
    Y = ux*left+uy*right
    X = right if ux else left
    if p == 4:
        X -= ratio(X*Y**2*unit, Y**3*unit, 4)*Y

    # Correct the lift in m^2 to annihilate every word of length ell.
    test = Matrix.vstack(*levels[ell])
    corrections, params = (test*columns(2)).gauss_jordan_solve(-test*Y*unit)
    corrections = corrections.xreplace({t: 0 for t in params})
    for coef, basis in zip(corrections, powers[2]):
        Y += coef*basis
    assert test*Y == zeros(test.rows, size)
    H = ratio(Y**(p-1)*unit, X**2*Y*unit, 4)
    S = ratio(X*Y**2*unit, X**(n-1)*unit, n)
    omega_X = ratio(mark, X**n*unit, n+1)
    assert H and S and omega_X

    # Normalize H, then eliminate the real kth root by returning |d|^m.
    S0 = S*(1/(2*abs(H)) if p == 4 else (Rational(-2, 3)/H)**2)
    omega_sign = sign(omega_X)*sign(S0)**(n % 2)
    d_sign = 1 if k % 2 else -omega_sign
    b = omega_sign if k % 2 else -sign(S0)*d_sign
    c = 1 if p == 3 else -b*sign(H)
    magnitude = Rational(k, m)**k*Rational(2, n)**n*abs(S0)**n/abs(omega_X)**k
    return p, k, b, c, d_sign, magnitude


def example(p, k, b, c, d):
    """Produce multiplication matrices directly from a polynomial."""
    n = (4 if p == 4 else 6)+k
    f = c*y**p+b*x**2*y**2+d*x**n
    # Cut away any other critical points. All local solutions have x=0
    # after imposing this power, and the derivative in y then gives y=0.
    G = groebner([f.diff(x), f.diff(y), x**(n+2)], y, x, domain=QQ)
    basis = [x**i for i in range(n+1)]+[y, x*y, x**2*y]+([y**2] if p == 4 else [])
    size = len(basis)

    def vec(expr):
        reduced = Poly(G.reduce(expr)[1], x, y, domain=QQ)
        result = Matrix([reduced.coeff_monomial(w) for w in basis])
        assert sum(a*w for a, w in zip(result, basis)) == reduced.as_expr()
        return result

    X, Y = [Matrix.hstack(*(vec(t*w) for w in basis)) for t in (x, y)]
    change = eye(size)
    for i in range(size-1):
        change[i+1, i] = (-1)**i*(i+1)
    inv = change.inv()
    L = -2*X+Y+X**2+X*Y
    R = X+3*Y-2*X**2+Y**2
    return change*L*inv, change*R*inv, change*vec(x**0), change*vec(f)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    count = 0
    for p, k, b in product([3, 4], [1, 2, 3, 4, 7], [-1, 1]):
        for c in ([1] if p == 3 else [-1, 1]):
            for d in [Rational(3, 5), Rational(7, 3)*(-1 if k % 2 == 0 else 1)]:
                m = 4 if p == 4 else 6
                assert read_mark(*example(p, k, b, c, d)) == (p, k, b, c, sign(d), abs(d)**m)
                count += 1
    print(f"Recovered the series, signs and modulus in {count} changed bases.")
