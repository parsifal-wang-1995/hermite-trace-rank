"""Generic Newton diagrams and exact rank computations for small examples.

The exponent vectors give the convex hull plus the nonnegative orthant.
All lattice coefficients in this region are free. For a homogeneous simplex
the answer is closed form. Otherwise a symbolic calculation can be costly.
"""
import argparse
from itertools import combinations
from math import comb

import sympy as sp

from four_readings import add, monomials, multiplicities, readings, terms
from pham_stokes import Grid


def check_vertices(vertices):
    if not vertices or not vertices[0]:
        raise ValueError("Supply nonempty exponent vectors")
    n = len(vertices[0])
    for v in vertices:
        if len(v) != n or any(not isinstance(d, int) or d < 0 for d in v) or sum(v) < 2:
            raise ValueError("Expected nonnegative exponent vectors of degree at least two")
    return n


def failure(vertices):
    """A coordinate stratum failing the isolation criterion, or None."""
    n = check_vertices(vertices)
    for size in range(1, n+1):
        for subset in combinations(range(n), size):
            outside = sorted(set(range(n))-set(subset))
            if any(all(v[i] == 0 for i in outside) for v in vertices):
                continue
            neighbours = {i for v in vertices if sum(v[j] for j in outside) == 1
                          for i in outside if v[i] == 1}
            if len(neighbours) < size:
                return subset
    return None


def normals(vertices):
    """Vertices of the polyhedron of supporting weights w>=0 with w*v>=1."""
    n = check_vertices(vertices)
    constraints = [(v, 1) for v in vertices]
    constraints.extend((e, 0) for e in monomials(1, n))
    output = set()
    for active in combinations(constraints, n):
        mat = sp.Matrix([v for v, _ in active])
        if mat.det():
            w = tuple(mat.inv()*sp.Matrix([c for _, c in active]))
            if all(sum(x*y for x, y in zip(w, v)) >= c for v, c in constraints):
                output.add(w)
    assert output
    return sorted(output)


def hilbert(variables, equations, degree):
    """Truncated length over the field of rational functions in the coefficients."""
    n = len(variables)
    mons = [m for d in range(degree+1) for m in monomials(d, n)]
    idx = {m: i for i, m in enumerate(mons)}
    rows = []
    for eq in equations:
        row = terms(eq, variables)
        for shift in mons:
            nonzero = {idx[add(shift, m)]: c for m, c in row if sum(shift)+sum(m) <= degree}
            if nonzero:
                rows.append(nonzero)
    matrix = sp.SparseMatrix(len(rows), len(mons),
                             {(i, j): c for i, row in enumerate(rows) for j, c in row.items()})
    return len(mons)-matrix.to_DM().rank()


def generic_jet(vertices):
    """Stop at the first plateau. The returned jet fixes the entire gradient ideal."""
    n = check_vertices(vertices)
    missing = failure(vertices)
    if missing is not None:
        raise ValueError(f"Non-isolated on coordinate subset {missing}")
    facets = normals(vertices)
    variables = sp.symbols(f"x0:{n}")
    f = sp.S.Zero
    lengths = [1]
    bound = max(map(sum, vertices))**n
    for degree in range(2, bound+2):
        for m in monomials(degree, n):
            if all(sum(x*y for x, y in zip(w, m)) >= 1 for w in facets):
                coefficient = sp.Symbol("c_"+"_".join(map(str, m)))
                f += coefficient*sp.prod(x**j for x, j in zip(variables, m))
        gradient = tuple(sp.diff(f, x) for x in variables)
        lengths.append(hilbert(variables, gradient, degree-1))
        if lengths[-1] == lengths[-2]:
            return variables, gradient, lengths
    raise AssertionError("The isolation bound was exceeded")


def simplex(n, p):
    """Generic form of degree p+1 in n variables, allowing higher terms."""
    if p < 1 or n < 1:
        raise ValueError("Dimension and derivative degree must be positive")
    mu = p**n
    c = n*(p-1)*p**(n-1)
    extra = comb(mu//2, 2) if p % 2 == 0 else 0
    numerators = ((p+1)*mu*(mu-1)-3*p*c, 3*(p+1)*comb(mu, 3),
                  3*(p+1)*comb(mu, 4)+extra)
    denominators = (2*p, p, p)
    assert all(b % d == 0 for b, d in zip(numerators, denominators))
    return mu, (c, *(b//d for b, d in zip(numerators, denominators)))


def from_vertices(vertices):
    """Use shortcuts proved for the simplex and the small corank cases."""
    n = check_vertices(vertices)
    degree = min(map(sum, vertices))
    if all(any(v[i] == sum(v) == degree for v in vertices) for i in range(n)):
        return simplex(n, degree-1)
    variables, gradient, lengths = generic_jet(vertices)
    mu = lengths[-1]
    corank = lengths[1]-1
    if corank <= 1:
        return mu, Grid([mu]).compute()
    if corank == 2 and mu == 4:
        return mu, Grid([2, 2]).compute()
    coeffs = sp.symbols(f"a0:{n}")
    probe = 0
    for d in (1, 2):
        for m in monomials(d, n):
            c = sp.Symbol("q_"+"_".join(map(str, m)))
            probe += c*sp.prod(x**i for x, i in zip(variables, m))
    rank, data = readings(variables, gradient, coeffs, probe, limit=mu)
    assert rank == mu
    return mu, multiplicities(rank, data)


def leading_coincidences(form, variables, direction):
    """Exact count of leading pure relations on four small homogeneous examples."""
    u, v = sp.symbols("u v")
    p = sp.Poly(form, *variables).total_degree()-1
    equations = [sp.diff(form, x)-a for x, a in zip(variables, direction)]
    equations.append(u-sum(x*a for x, a in zip(variables, direction)))
    poly = sp.groebner(equations, *variables, u, order="lex")[-1]
    position = sp.Poly(poly, u, domain=sp.QQ).monic()
    assert position.is_sqf and position.degree() == p**len(variables)
    f = position.as_expr()
    ordered = sp.Poly(sp.resultant(f, f.subs(u, v-u), u), v, domain=sp.QQ)
    diagonal = sp.Poly(f.subs(u, v/2), v, domain=sp.QQ).monic()
    off = ordered.exquo(diagonal)
    assert sp.gcd(diagonal, off).degree() == 0
    # Every unordered pair occurs twice. A pair of unequal unordered pairs
    # with equal sum is necessarily disjoint since the positions separate.
    factors = sp.sqf_list(off)[1]
    assert all(m % 2 == 0 for _, m in factors)
    return sum(comb(m//2, 2)*poly.degree() for poly, m in factors)


def tests():
    assert failure([(2, 1), (3, 1)]) == (1,)
    assert failure([(2, 1), (0, 3)]) is None
    assert failure([(1, 1, 0), (0, 1, 1)]) == (0, 2)
    for d in range(1, 22):
        assert simplex(1, d)[1] == Grid([d]).compute()
    assert simplex(2, 2) == (4, (4, 3, 18, 5))
    assert simplex(2, 3) == (9, (12, 30, 336, 504))
    assert simplex(3, 2) == (8, (12, 24, 252, 318))
    assert Grid([3, 3]).compute()[-1] == 507
    assert Grid([2, 2, 2]).compute()[-1] == 321
    x, y, z = sp.symbols("x y z")
    for b in (0, 1):
        quartic = (x**4+y**4)/4 + b*x**2*y**2
        cubic = (x**3+y**3+z**3)/3 + b*x*y*z
        assert leading_coincidences(quartic, (x, y), (2, 3)) == (9, 0)[b]
        assert leading_coincidences(cubic, (x, y, z), (2, 3, 7)) == (12, 6)[b]
    cases = [
        ([(3, 0), (0, 3)], [1, 3, 4, 4]),
        ([(2, 1), (0, 3)], [1, 3, 4, 4]),
        ([(4, 0), (0, 2)], [1, 2, 3, 3]),
        ([(3, 0), (1, 2), (0, 4)], [1, 3, 4, 4]),
        ([(2, 0), (1, 2)], [1, 2, 3, 3]),
    ]
    for vertices, expected in cases:
        _, _, lengths = generic_jet(vertices)
        assert lengths == expected
        mu, data = from_vertices(vertices)
        assert mu == expected[-1]
        print(vertices, "truncated lengths", lengths, "counts", data)
    print("Verified isolation tests, symbolic plateaus, four pair-sum eliminations and simplex counts.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vertices", nargs="*", help="comma-separated exponent vector")
    args = parser.parse_args()
    if args.vertices:
        verts = [tuple(map(int, text.split(","))) for text in args.vertices]
        result = from_vertices(verts)
        print("Milnor number", result[0])
        print("Caustic, Maxwell, mixed and pure Stokes multiplicities", result[1])
    else:
        tests()
