"""Bifurcation multiplicities by four trace matrices over an unsplit disk.

The input is a polynomial presentation of a finite local complete intersection.
The returned multiplicities apply to gradient algebras with generic direction
and quadratic probe. Constant rational specializations give exact line data
but do not by themselves certify genericity. SymPy indeterminates are allowed
for exact generic calculations on small examples.
"""
from fractions import Fraction
from itertools import combinations
from math import comb

import sympy as sp


def monomials(degree, n):
    """Exponent vectors of fixed degree, without an ambient rectangular grid."""
    if n == 1:
        yield (degree,)
    else:
        for d in range(degree+1):
            for tail in monomials(degree-d, n-1):
                yield (d,)+tail


def add(p, q):
    return tuple(a+b for a, b in zip(p, q))


def terms(f, variables):
    return [(m, c) for m, c in sp.Poly(f, *variables).terms() if c]


def quotient(variables, equations, limit):
    """Find a monomial basis and multiplication by the state coordinates at t=0."""
    n = len(variables)
    if n == 0 or n != len(equations):
        raise ValueError("Use one equation per variable")
    zero = (0,)*n
    rows = [terms(f, variables) for f in equations]
    if any(not r or any(m == zero for m, _ in r) for r in rows):
        raise ValueError("Each equation must be nonzero and vanish at zero")
    previous = 1
    for degree in range(1, limit+1):
        mons = [m for d in range(degree, -1, -1) for m in monomials(d, n)]
        idx = {m: i for i, m in enumerate(mons)}
        entries = {}
        count = 0
        for row in rows:
            first = min(sum(m) for m, _ in row)
            for d in range(degree-first+1):
                for shift in monomials(d, n):
                    for m, c in row:
                        if sum(m)+d <= degree:
                            entries[count, idx[add(m, shift)]] = c
                    count += 1
        rref, pivots = sp.SparseMatrix(count, len(mons), entries).rref()
        mu = len(mons)-len(pivots)
        if mu > limit:
            break
        if mu != previous:
            previous = mu
            continue
        # Equality forces m^degree = 0 in the quotient by Nakayama.
        free = sorted(set(range(len(mons)))-set(pivots), reverse=True)
        basis = [mons[i] for i in free]
        assert basis[0] == zero and max(map(sum, basis)) < degree
        reduction = sp.zeros(mu, len(mons))
        for i, j in enumerate(free):
            reduction[i, j] = 1
            for k, col in enumerate(pivots):
                reduction[i, col] = -rref[k, j]
        matrices = []
        for e in monomials(1, n):
            i = e.index(1)
            matrices.append((i, reduction[:, [idx[add(e, m)] for m in basis]]))
        return basis, [a for _, a in sorted(matrices)]
    raise ValueError(f"Local length exceeds {limit} or is infinite")


def split_power(m):
    j = next(k for k, r in enumerate(m) if r)
    return j, m[:j]+(m[j]-1,)+m[j+1:]


def lifted(variables, equations, basis, central, direction, precision):
    """Hensel lifting in a fixed basis, with one repeated linear solve."""
    n, mu = len(variables), len(basis)
    if len(direction) != n:
        raise ValueError("Incompatible direction")
    rows = [terms(f, variables) for f in equations]
    zero, unit = sp.zeros(mu), sp.eye(mu)[:, 0]
    if precision == 1:
        return [[a] for a in central]
    series = [central]

    def constraints(k):
        # Only the degree k coefficient is required. Multiplication words
        # act on the column of 1, and commutation makes their order immaterial.
        cache = {}

        def word(m, degree):
            if not any(m):
                return unit if not degree else sp.zeros(mu, 1)
            if (m, degree) not in cache:
                i, rest = split_power(m)
                cache[m, degree] = sum((series[l][i]*word(rest, degree-l)
                                       for l in range(degree+1)), sp.zeros(mu, 1))
            return cache[m, degree]

        values = []
        for i, j in combinations(range(n), 2):
            xy = sum((series[l][i]*series[k-l][j] - series[l][j]*series[k-l][i]
                      for l in range(k+1)), zero)
            values.extend(xy)
        for row, a in zip(rows, direction):
            val = sum((c*word(m, k) for m, c in row), sp.zeros(mu, 1))
            values.extend(val - (a if k == 1 else 0)*unit)
        for m in basis[1:]:
            values.extend(word(m, k))
        return sp.Matrix(values)

    def unpack(flat):
        return [sp.Matrix(mu, mu, flat[i*mu*mu:(i+1)*mu*mu]) for i in range(n)]

    unknowns = [sp.Dummy() for _ in range(n*mu*mu)]
    series.append(unpack(unknowns))
    coeff, _ = sp.linear_eq_to_matrix(constraints(1), *unknowns)
    pivot_rows = list(coeff.T.rref()[1])
    assert len(pivot_rows) == len(unknowns)
    inverse = coeff[pivot_rows, :].inv(method="DM")
    for k in range(1, precision):
        if k > 1:
            series.append(None)
        series[k] = [zero]*n
        rhs = -constraints(k)
        solution = (inverse*rhs[pivot_rows, :]).applyfunc(sp.cancel)
        assert (coeff*solution-rhs).applyfunc(sp.cancel).is_zero_matrix
        series[k] = unpack(list(solution))
    return [[coefficient[i] for coefficient in series] for i in range(n)]


def trace_product(a, b):
    """Trace of a*b without forming off-diagonal entries."""
    return sum(x*y for x, y in zip(a, b.T))


def product_series(a, b, zero, multiply):
    return [sum((multiply(a[j], b[k-j]) for j in range(k+1)), zero)
            for k in range(len(a))]


def times(a, b):
    return a*b


def traces(variables, basis, matrices, probe):
    """Ordinary trace pairing and the three univariate power sum lists."""
    mu = len(basis)
    n = len(variables)
    length = len(matrices[0])
    zero = sp.zeros(mu)
    identity = [sp.eye(mu)]+[zero]*(length-1)
    cache = {(0,)*n: identity}

    def image(m):
        if m not in cache:
            j, rest = split_power(m)
            cache[m] = product_series(matrices[j], image(rest), zero, times)
        return cache[m]

    ordinary = [sp.zeros(mu) for _ in range(length)]
    for j, m in enumerate(basis):
        for l in range(j+1):
            val = product_series(image(m), image(basis[l]), 0, trace_product)
            for k, v in enumerate(val):
                ordinary[k][j, l] = ordinary[k][l, j] = v

    rows = [(c, image(m)) for m, c in terms(probe, variables)]
    value = [sum((c*w[k] for c, w in rows), zero) for k in range(length)]
    p, minus, plus = [], [], []
    power = identity
    for d in range(mu*(mu+1)-1):
        p.append([sp.expand(a.trace()) for a in power])
        if d < mu*(mu+1)-2:
            power = [p.applyfunc(sp.expand) for p in product_series(power, value, zero, times)]
        all_pairs = [sp.S.Zero]*length
        for j in range(d//2 + 1):
            m = comb(d, j)*(1 if 2*j == d else 2)
            v = product_series(p[j], p[d-j], 0, times)
            all_pairs = [a+m*b for a, b in zip(all_pairs, v)]
        minus.append([sp.expand((a-2**d*b)/2) for a, b in zip(all_pairs, p[d])])
        plus.append([sp.expand((a+2**d*b)/2) for a, b in zip(all_pairs, p[d])])

    def hankel(seq, size):
        return [sp.Matrix(size, size, lambda i, j: seq[i+j][k]) for k in range(length)]

    return (ordinary, hankel(p, mu), hankel(minus, comb(mu, 2)),
            hankel(plus, comb(mu+1, 2)))


def initial_determinant(block, size, precision):
    """Small symbolic shortcut by row and column weights and a minor expansion.

    Scale t=u^b, then remove u^(a*i) from row i and column i. Inspect only
    coefficients before the loss of accuracy. A return of None requests the
    general reduction. The subset expansion is used only for small matrices.
    """
    ring = block.domain
    entries = block.to_dod()
    weights = [Fraction(i//size, i % size+j) for i, row in entries.items()
               for j in row if i % size+j]
    shift = min(weights + [Fraction(precision-1, 2*(size-1))])
    a, b = shift.numerator, shift.denominator
    stop = min(precision*b-2*a*(size-1), 4*b+1)
    table = [[{} for _ in range(size)] for _ in range(size)]
    for i, row in entries.items():
        for j, coefficient in row.items():
            p = b*(i//size)-a*(i % size+j)
            assert p >= 0
            if p < stop:
                table[i % size][j][p] = coefficient
    minors = {0: {0: ring.one}}
    for i in range(size):
        new = {}
        for mask, poly in minors.items():
            for j in range(size):
                if mask & (1 << j) or not table[i][j]:
                    continue
                sign = -1 if (mask >> (j+1)).bit_count() % 2 else 1
                target = new.setdefault(mask | (1 << j), {})
                for p, u in poly.items():
                    if u:
                        for q, v in table[i][j].items():
                            if p+q < stop:
                                target[p+q] = target.get(p+q, ring.zero)+sign*u*v
        minors = new
    powers = [p for p, v in minors.get((1 << size)-1, {}).items() if v]
    if powers:
        order, rem = divmod(min(powers)+a*size*(size-1), b)
        assert rem == 0
        return order
    return None


def trace_order(coeffs):
    """Value of a determinant from truncated coefficients, or None if unresolved."""
    n = coeffs[0].rows
    if n == 0:
        return 0
    block = sp.Matrix.vstack(*coeffs).to_DM()
    if block.domain.is_Field and not block.domain.is_QQ:
        _, block = block.clear_denoms(convert=True)
    if 2 <= n <= 10 and block.domain.is_PolynomialRing:
        first = initial_determinant(block, n, len(coeffs))
        if first is not None:
            return first
    cols = list(range(n))
    rows = [block.extract(list(range(n*i, n*(i+1))), cols) for i in range(len(coeffs))]
    total = 0
    while rows:
        # Fraction-free null relations. Row operations at t=0 need only
        # be invertible over the coefficient field.
        kernel = rows[0].transpose().nullspace()
        rank_loss = kernel.shape[0]
        if not rank_loss:
            return total
        total += rank_loss
        support = kernel.to_dod()
        free = [max(support[i]) for i in range(rank_loss)]
        pivots = [j for j in cols if j not in free]
        assert len(set(free)) == rank_loss
        assert all(j == free[i] or j not in free for i in support for j in support[i])
        if not kernel.domain.is_Field:
            # Remove the common polynomial factor per relation, often a
            # substantial saving before the next matrix product.
            kernel = kernel.extract([0], cols).primitive()[1].vstack(*[
                kernel.extract([i], cols).primitive()[1] for i in range(1, rank_loss)
            ])
        # Carry the independent rows along. The null relations start at
        # order one. Divide them by t, losing one digit of joint precision.
        rows = [a.extract(pivots, cols).vstack(kernel*b) for a, b in zip(rows, rows[1:])]
    return None


def readings(variables, equations, direction, probe, limit=20):
    basis, central = quotient(variables, equations, limit)
    mu = len(basis)
    last = mu*(mu+1)-1
    symbols = set().union(*(sp.sympify(expr).free_symbols
                            for expr in (*equations, *direction, probe)))
    precision = last if symbols-set(variables) and mu <= 4 else min(last, 5)
    while True:
        matrices = lifted(variables, equations, basis, central, direction, precision)
        orders = tuple(map(trace_order, traces(variables, basis, matrices, probe)))
        if None not in orders:
            return mu, tuple(sp.Rational(o, 2) for o in orders)
        if precision == last:
            raise ValueError("Check whether the direction or probe is exceptional")
        precision = min(2*precision, last)


def multiplicities(mu, data):
    d, s, minus, plus = data
    return (2*d, comb(mu, 2)+s-3*d, 3*comb(mu, 3)+plus-minus-3*s,
            3*comb(mu, 4)+minus-(mu-2)*s)


def tests():
    from pham_stokes import Grid

    x, y, a, b, c, u, v = sp.symbols("x y a b c u v")
    probe = x + 3*y + 2*x*y
    examples = [
        ((x,), (x,), (2,), x, (1,)),
        ((x,), (a*x**3+b*x**4,), (c,), u*x+v*x**2, (3,)),
        ((x,), (x**4,), (a,), u*x+v*x**2, (4,)),
        # Symbolic D4 direction and probe. Pure squares add a common
        # translation since the equations prescribe both squares.
        ((x, y), (x**2, y**2), (a, b), u*x+v*y+c*x*y, (2, 2)),
        ((x, y), (x**2+x*y**2, y**2), (2, 3), probe, (2, 2)),
        ((x, y), ((x+y)**2+x*y**2, y**2), (2, 3), probe, (2, 2)),
        ((x, y), (x**2, y**3), (2, 3), probe, (2, 3)),
        ((x, y), (x**2+x*y**3, y**3), (2, 3), probe, (2, 3)),
    ]
    for variables, equations, direction, g, exponents in examples:
        mu, values = readings(variables, equations, direction, g)
        result = multiplicities(mu, values)
        assert result == Grid(exponents).compute()
        print(equations, "readings", values, "counts", result, flush=True)
    # For x^4/4 + x*y^2/2 the two presentations use the same ideal.
    for equations in ((2*x**3+y**2, x*y), (2*x**3+y**2+x**2*y, x*y)):
        mu, values = readings((x, y), equations, (2, 3), probe)
        result = multiplicities(mu, values)
        assert result == (5, 6, 40, 20)
        print(equations, "readings", values, "counts", result, flush=True)
    # A linear form alone cannot separate the sums across the two
    # diagonals in this presentation of D4.
    try:
        readings((x, y), (x**2, y**2), (2, 3), x+3*y)
    except ValueError as exc:
        assert "exceptional" in str(exc)
    else:
        raise AssertionError("An identically repeated pair sum was missed")
    print("Exceptional linear probe detected.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    tests()
