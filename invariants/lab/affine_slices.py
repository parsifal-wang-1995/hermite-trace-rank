"""Saturated Gaussian score counts in a chart, full cone, and parallel section."""

from __future__ import annotations

from sympy import QQ, Matrix, Poly, diag, expand, groebner, symbols


def saturated(equations, guard, coords):
    inv = symbols("inv")
    equations = [*equations, inv * guard - 1]
    gb = groebner(equations, inv, *coords, order="grevlex", domain=QQ, method="f5b")
    if list(gb) == [1]:
        return 0
    assert gb.is_zero_dimensional
    lex = gb.fglm("lex")
    assert len(lex) == len(coords) + 1
    for v, p in zip([inv, *coords[:-1]], list(lex)[:-1]):
        assert (p - v).free_symbols <= {coords[-1]}
    assert all(lex.reduce(g)[1] == 0 for g in equations)
    q = Poly(lex[-1], coords[-1], domain=QQ)
    assert q.is_sqf
    return q.degree()


def count(basis, sample, affine):
    """Count the roots on X=constant+span of remaining directions."""
    n = sample.rows
    coords = symbols("u:" + str(len(basis) - 1))
    X = basis[0].copy()
    for U, x in zip(basis[1:], coords):
        X += U * x
    det = expand(X.det())
    f = expand((sample * X.adjugate()).trace())
    if affine:
        equations = [
            det * det.diff(x) + det * f.diff(x) - f * det.diff(x) for x in coords
        ]
        return saturated(equations, det, coords)
    # For the cone separate the disjoint charts by the first nonzero
    # parameter. Impose all ambient model directions on each chart.
    yield_count = 0
    for j in range(len(basis)):
        W = Matrix.zeros(n)
        for U, x in zip(basis[j:], [1, *coords]):
            W += U * x
        adj = W.adjugate()
        f = expand((sample * adj).trace())
        det = expand(W.det())
        if det == 0 or f == 0:
            continue
        score = n * adj * sample * adj - f * adj
        equations = [expand((U * score).trace()) for U in basis]
        if j == len(basis) - 1:
            if all(g == 0 for g in equations):
                yield_count += 1
        else:
            yield_count += saturated(equations, det * f, coords[: len(basis) - j - 1])
    return yield_count


def test(basis, sample, expected):
    cone = count(basis, sample, False)
    parallel = count(basis[1:], sample, False)
    affine = count(basis, sample, True)
    print(
        "size",
        sample.rows,
        "dimension",
        len(basis) - 1,
        "cone",
        cone,
        "parallel",
        parallel,
        "affine",
        affine,
        flush=True,
    )
    assert (cone, parallel, affine) == expected and cone + 2 * parallel == affine


def main():
    a = Matrix([[7, 1, 2], [1, 11, -1], [2, -1, 17]])
    b = Matrix([[2, 3, 5], [3, -1, 4], [5, 4, 3]])
    c = Matrix([[1, -2, 3], [-2, 5, 1], [3, 1, -2]])
    sample = Matrix([[13, -2, 4], [-2, 19, 1], [4, 1, 23]])
    test([a, b], sample, (3, 1, 5))
    test([a, b, c], sample, (7, 3, 13))
    test([x[:2, :2] for x in (a, b, c)], sample[:2, :2], (1, 1, 3))
    # Diagonal specializations, including a dependent triple.
    d = diag(2, 3, 5, 7)
    e = diag(1, 4, -2, 6)
    f = diag(7, -1, 5, 3)
    test([d, e, f], diag(5, 7, 11, 13), (7, 5, 17))
    for mat in (d, e, f):
        mat[2, 2] = mat[0, 0] + mat[1, 1]
    test([d, e, f], diag(5, 7, 11, 13), (3, 5, 13))


if __name__ == "__main__":
    main()
