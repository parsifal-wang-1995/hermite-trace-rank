"""Plane functions sharing a critical ideal and a split evaluation order.

Use exact rational linear algebra. Independently compute the central
de Rham kernel, Tjurina number and rank of the map to the Tjurina algebra.
Check the homogeneous lifting equations, slope test and polynomial
gradient identities. With --pencil print examples of exceptional slopes.
"""
from argparse import ArgumentParser

from functools import lru_cache

from flint import fmpq, fmpq_mat
from sympy import Matrix, Poly, Rational, S, diff, expand, factor, symbols, zeros

x, y, t, a = symbols("x y t a")


def family(m):
    n = 2*m
    return x**n+2*y**n+(x*y)**m*(x+y)


def linear_map(m, d, slope=None):
    """Rows on (U_0,...,U_{d-1},V_0,...,V_{d-1}) in increasing x powers."""
    n = 2*m
    N = n+d-1
    mat = zeros(d+1 if slope is None else 2*d, 2*d)

    def e(j):
        return m*(N*(m+1)-j)

    def h(j):
        return (m+1)*(N*m-j)

    for j in range(d):
        mat[j, j] = e(d-1-j)
        mat[j+1, j] = h(d-1-j)
        mat[j, d+j] = -h(j)
        mat[j+1, d+j] = -e(j)
        if slope is not None and j < d-1:
            mat[d+1+j, j] = d-1-j
            mat[d+1+j, d+j+1] = -slope*(j+1)
    return mat


def lift(m, d):
    """The polynomial L giving an exact lift on the slope-one line."""
    n = 2*m
    c = S.One
    L = (x+y)**d
    for j in range(0, d-1, 2):
        c = -c*(d-j)*(d-j-1)/((j+2)*((n+d)*(n+1)+d-j-3))
        L += c*(x+y)**(d-j-2)*(x-y)**(j+2)
    return expand(L)


def operators(m, d, U, V):
    n = 2*m
    N = n+d-1
    P, Q = (m+1)*x+m*y, m*x+(m+1)*y
    T = expand(P*U+Q*V)
    E = (N+1)*((n*P-(m+1)*x)*U-m*x*V)-N*m*T+x*diff(T, x)
    C = Matrix([[U+x*diff(U, x)/n, y*diff(V, x)/n],
                [x*diff(U, y)/n, V+y*diff(V, y)/n]])
    G = x**n*U+2*y**n*V+S(N)/(n*(N+1))*(x*y)**m*T
    return T, expand(E), C, G


def check_linear(m, d):
    rows = linear_map(m, d)
    # The mixed coefficients of P U+Q V, together with E, are coordinates.
    mixed = zeros(d-1, 2*d)
    for j in range(1, d):
        mixed[j-1, j-1] = mixed[j-1, d+j] = m+1
        mixed[j-1, j] = mixed[j-1, d+j-1] = m
    assert rows.col_join(mixed).det(method="domain-ge")
    if d > m-2:
        return
    assert linear_map(m, d, 0).det(method="domain-ge")
    assert linear_map(m, d, 1).rank() == 2*d-1
    # Evaluation of T at (1,-1) on ker E.
    test = Matrix([[(-1)**(d-1-j)*s for s in (1, -1) for j in range(d)]])
    assert rows.col_join(test).rank() == d+2

    L = lift(m, d)
    U, V = L.diff(x), L.diff(y)
    T, E, C, G = operators(m, d, U, V)
    assert not E
    assert (T.subs({x: 1, y: -1}) == 0) == (d % 2 == 1)

    def grad(p):
        return Matrix([diff(p, v) for v in (x, y)])

    n, N = 2*m, 2*m+d-1
    F = family(m)+t*(x+y)
    perturb = G+t*Rational(N, n)*L
    assert (grad(perturb)-C*grad(F)).applyfunc(expand).is_zero_matrix

    # The first new height coefficient is read in the leading split grid.
    leading = expand(x**n*U+2*y**n*V+Rational(N, n)*L)
    expected = Rational(n-1, n)*L
    from sympy import reduced
    _, rem = reduced(leading-expected, [n*x**(n-1)+1, 2*n*y**(n-1)+1], x, y)
    assert rem == 0


def central(m):
    """Reduce in ordinary jets, without using the closed multiplication table."""
    n = 2*m
    cutoff = 2*n-3
    words = [(d-j, j) for d in range(cutoff+1) for j in range(d+1)]
    index = {w: i for i, w in enumerate(words)}
    size = len(words)

    def multiples(p, exponents):
        return [multiply(p, a) for a in exponents]

    def multiply(p, a):
        row = [0]*size
        for (i, j), c in p.items():
            if sum(a)+i+j <= cutoff:
                row[index[a[0]+i, a[1]+j]] = c
        return row

    def partial(p, j):
        return {(u-int(j == 0), v-j): c*(u, v)[j]
                for (u, v), c in p.items() if (u, v)[j]}

    f = {w: int(c) for w, c in Poly(family(m), x, y).terms()}
    grad = [partial(f, i) for i in (0, 1)]
    rows = [multiply(g, w) for g in grad for w in words if sum(w)+n-1 <= cutoff]
    echelon, rank = fmpq_mat(rows).rref()
    relations = echelon.tolist()[:rank]
    pivots = {next(i for i, v in enumerate(row) if v): row for row in relations}
    free = [i for i in range(size) if i not in pivots]
    basis = [words[i] for i in free]
    assert all(sum(w) < cutoff for w in basis) and len(basis) == (n-1)**2
    projection = fmpq_mat([[-pivots[i][j] if i in pivots else int(i == j) for j in free]
                           for i in range(size)])

    def derivative_rows(pairs):
        blocks = [(fmpq_mat([multiply(partial(p, i), w) for p, w in pairs])*projection).tolist()
                  for i in (0, 1)]
        return [a+b for a, b in zip(*blocks)]

    hessian = derivative_rows([(g, w) for g in grad for w in basis])
    differential = derivative_rows([({w: 1}, (0, 0)) for w in basis])
    multiplication = fmpq_mat(multiples(f, basis))*projection
    mu = len(free)
    h = fmpq_mat(hessian).rank()
    marks = mu-1-fmpq_mat(hessian+differential).rank()+h
    tau = mu-multiplication.rank()
    # The differential on the principal ideal generated by the mark.
    extra = (multiplication*fmpq_mat(differential)).tolist()
    image = marks-(mu-tau)+(fmpq_mat(hessian+extra).rank()-h)
    assert (marks, tau, image) == ((m-2)**2+1, mu-(m-1)*(m-2), m-3)
    return mu, tau, marks, image


def surviving(m, d, slope):
    """Project the homogeneous equations to the surviving rectangle."""
    lo, hi = max(0, d-m+2), min(m-2, d)
    eq = linear_map(m, d, slope)
    idx = list(range(lo, hi+1))+[d+i for i in range(max(1, lo), min(d-1, hi)+1)]
    A = eq[idx, :]
    M = zeros(hi-lo+1, 2*d)
    for i in range(lo, hi+1):
        if i < d:
            M[i-lo, i] = m
            M[i-lo, d+i] = m+1
        if i > 0:
            M[i-lo, i-1] = m+1
            M[i-lo, d+i-1] = m
    test = Matrix([[(-1)**(d-i) for i in range(d+1)]])*M if not lo else zeros(1, 2*d)
    return A.col_join(M).rank()-A.rank(), A.col_join(test).rank()-A.rank()


def weighted_jet_bound(m, slope):
    """Independent finite upper bound on the centered image of the arc.

    Reduce x^r and y^r with the exact two critical equations. The parameter
    has weight r. Each replacement lowers pure exponents or gains weight.
    Test stationarity through weight 2n-5 and project to the central algebra.
    """
    n, r, top = 2*m, 2*m-1, 4*m-4

    def basis(limit):
        return [(i, j, l) for i in range(r) for j in range(r) for l in range(2)
                if i+j+r*l <= limit]

    degree = basis(top-1)
    closed = [a for a in basis(top) if not a[2]]

    @lru_cache(None)
    def reduce_power(i, j, l):
        if i+j+r*l > top:
            return {}
        if i < r and j < r:
            return {(i, j, l): 1}
        if i >= r:
            i -= r
            terms = [(1, i, j, l+1), (m+1, m+i, m+j, l), (m, m-1+i, m+1+j, l)]
            den = n
        else:
            j -= r
            terms = [(slope, i, j, l+1), (m+1, m+i, m+j, l), (m, m+1+i, m-1+j, l)]
            den = 2*n
        result = {}
        for c, u, v, w in terms:
            for key, value in reduce_power(u, v, w).items():
                result[key] = result.get(key, 0)-fmpq(c, den)*value
        return result

    rows, joined = [], []
    for l in range(2):
        for i in range(top-r*l+1):
            for j in range(top-r*l-i+1):
                p = reduce_power(i-1, j, l) if i else {}
                q = reduce_power(i, j-1, l) if j else {}
                h = reduce_power(i, j, l)
                row = [i*p.get(u, 0) for u in degree]+[j*q.get(u, 0) for u in degree]
                rows.append(row)
                joined.append(row+[h.get(u, 0) for u in closed])
    return fmpq_mat(joined).rank()-fmpq_mat(rows).rank()-1


def check_arc(m, slope):
    data = [surviving(m, d, slope) for d in range(2, 2*m-3)]
    marks = 1+sum(h for h, _ in data)
    contact = sum(r for _, r in data)
    assert marks == weighted_jet_bound(m, slope)
    if slope == 1:
        assert marks == 3*m-7 and contact == (m-2)//2
    if slope == 2:
        assert marks == 2*m-4 and contact == 0
    n = 2*m
    mu = (n-1)**2
    return marks, contact, mu*(n-1)-1-marks, mu*(n-1)-1-(m-1)*(m-2)-contact


def symbolic():
    m, d = symbols("m d")
    a0 = 2*m*m*(m+1)
    b = 1+2*(2*m+d-1)*(m+1)
    T = 4*a0-1
    positive = 4*(d-1)*(m+1)*(2*d*m**2-d+4*m**3+2*m**2-2*m)
    i = symbols("i")
    r = 2*m
    test = m**2*(r+1)**2*(i+1)*(d-i)-(m+1)**2*(r*i+d-i)*(i+1+r*(d-i-1))
    lower = d*(4*m**4+6*m**3+4*m**2-1-2*d*m*(m+1)**2)+(4*m**2+2*m-1)*i*(d-1-i)
    assert not expand(test-lower)
    assert not expand(2*(m+d)*T+2*b*(m*b-d*(2*m+1))-(b+2*m+1)*(T-1)-positive)
    U = -m*(m+2)*x*x/(m+1)**2+2*x*y/(4*m**3+8*m**2+2*m-1)+y*y
    V = -U.subs({x: y, y: x}, simultaneous=True)
    value, residual, _, _ = operators(m, 3, U, V)
    assert not factor(residual)
    assert not factor(value.subs({x: 1, y: -1}) -
        2*(2*m+3)*(2*m**2-1)/((m+1)**2*(4*m**3+8*m**2+2*m-1)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pencil", type=int, help="also factor the slope tests at m")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    symbolic()
    for m in range(4, 9):
        for d in range(2, 2*m-3):
            check_linear(m, d)
        print("m, Milnor, Tjurina, centered marks, contact image:", m, *central(m), flush=True)
        for slope in (1, 2):
            print("  slope, arc marks, contact image, two colengths:",
                  slope, *check_arc(m, slope), flush=True)
    if args.pencil:
        for d in range(2, args.pencil-1):
            D = linear_map(args.pencil, d, a).det(method="domain-ge")
            print(f"degree {d}, determinant:", factor(D))
