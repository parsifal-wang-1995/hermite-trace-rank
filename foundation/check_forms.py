"""Compute stationary lifts, the space of marks and the real sign tests.

Work over the rationals. An order cutoff is certified before use. For the
gradient ideal I of f the possible lifts with the same mark as f differ
by v.grad(f), where v is in the kernel of the Hessian on R = S/I.
The matrix for one direction is read modulo m I.
"""
from itertools import product

from sympy import (I, Matrix, Poly, QQ, eye, expand, factor, groebner,
                   prod, symbols, zeros)

x, y, z = symbols("x y z")


def calculate(f, variables, cutoff):
    k = len(variables)
    grad = [f.diff(t) for t in variables]
    hess = [[g.diff(t) for t in variables] for g in grad]
    origin = dict.fromkeys(variables, 0)
    assert all(g.subs(origin) == 0 for g in grad+sum(hess, []))
    # Reduce at the origin. If m^d vanishes modulo I plus m^(d+1),
    # Nakayama gives m^d contained in I, hence m^(d+1) contained in m I.
    powers = [t**(cutoff+1) for t in variables]
    basis = groebner(grad+powers, *variables, domain=QQ, order="grevlex")
    multi = [a for a in product(range(cutoff+1), repeat=k) if sum(a) <= cutoff]

    def mon(a):
        return prod(t**e for t, e in zip(variables, a))

    assert all(basis.reduce(mon(a))[1] == 0 for a in multi if sum(a) == cutoff)
    lead = [g.LM(order=basis.order).exponents for g in basis.polys]
    words = [mon(a) for a in multi if not any(
        all(b <= c for b, c in zip(v, a)) for v in lead)]
    mu = len(words)

    def vector(g):
        normal = Poly(basis.reduce(expand(g))[-1], *variables, domain=QQ)
        return Matrix([normal.coeff_monomial(w) for w in words])

    def block(col):
        return Matrix.vstack(*(vector(g) for g in col))

    directions = [(i, m) for i in range(k) for m in words]
    hessian = Matrix.hstack(*(block([row[i]*m for row in hess]) for i, m in directions))
    differential = Matrix.hstack(*(block([m.diff(t) for t in variables]) for m in words))
    marks = mu-1+hessian.rank()-hessian.row_join(differential).rank()
    kernel = hessian.nullspace()
    conormal = groebner([t*g for t in variables for g in grad]+powers,
                         *variables, domain=QQ, order="grevlex")

    def reduce_col(poly):
        return conormal.reduce(expand(poly))[-1]

    generators = list(map(reduce_col, grad))
    span = Matrix([[Poly(g, *variables).coeff_monomial(mon(a)) for g in generators]
                   for a in multi])
    assert span.rank() == k
    rows = span.T.rref()[1]
    decoder = span[list(rows), :].inv()
    tests = []
    for v in kernel:
        lift = sum(c*m*grad[i] for c, (i, m) in zip(v, directions))
        table = zeros(k, k)
        for i, t in enumerate(variables):
            value = reduce_col(lift.diff(t))
            reduced = Poly(value, *variables)
            coefs = decoder*Matrix([reduced.coeff_monomial(mon(multi[j])) for j in rows])
            table[i, :] = coefs.T
            assert expand(value-sum(a*g for a, g in zip(coefs, generators))) == 0
        if not table.is_zero_matrix:
            tests.append(table)
    # Keep only independent directions in matrix space.
    if tests:
        pivots = Matrix.hstack(*(m.reshape(k*k, 1) for m in tests)).rref()[1]
        tests = [tests[i] for i in pivots]
    params = symbols("t:"+str(len(tests)))
    linear = sum((t*m for t, m in zip(params, tests)), eye(k))
    determinant = expand(linear.det())
    return mu, marks, len(kernel), vector(f).is_zero_matrix, determinant


def example(name, f, variables, cutoff, length, marks, real, pairs):
    mu, dim, tangent, zero, D = calculate(f, variables, cutoff)
    assert (mu, dim, zero) == (length, marks, marks == 0)
    if D.free_symbols:
        factors = Poly(D, *sorted(D.free_symbols, key=str), extension=I).factor_list()[1]
        # For these examples all factors are linear over Q(i), so the
        # factorization has already reached the absolute factors.
        assert all(g.total_degree() == 1 for g, _ in factors)
        fixed = sum(all(v.is_real for v in g.monic().coeffs()) for g, _ in factors)
        assert (fixed, len(factors)-fixed) == (real, 2*pairs)
    else:
        assert D == 1 and real == pairs == 0
    print(f"{name}  length {mu}, centered marks {dim}, derivations {tangent}, "
          f"determinant {factor(D)}, sign patterns {2**real}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    example("A3", x**4, (x,), 3, 3, 0, 1, 0)
    example("two cubics", x**3+y**3, (x, y), 3, 4, 0, 2, 0)
    example("harmonic cubic", x**3-3*x*y**2, (x, y), 3, 4, 0, 0, 1)
    example("two distinct even powers", x**4+y**6, (x, y), 7, 15, 0, 2, 0)
    example("X9", x**4+x**2*y**2+y**4, (x, y), 5, 9, 0, 1, 0)
    F = y**4+x**2*y**2+x**5
    example("X10", F, (x, y), 6, 10, 1, 0, 0)
    example("X10 and A3", F+z**4, (x, y, z), 8, 30, 1, 1, 0)
