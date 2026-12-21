"""Exact tests for the same four likelihood heights in two different chambers.

The analytic implicit function theorem in the paper gives an infinite lift.
Here we independently expand the *actual* rational profiled objective after
exponentiation, including all high-degree terms of the statistical model.
"""
from itertools import combinations, permutations

from sympy import Matrix, QQ, Rational as Q, expand, ring, symbols
from sympy.polys.ring_series import rs_mul, rs_series_inversion

from covariance_jets import indices, moment_system, multinomial

R, t = ring("t", QQ)
X, Y = symbols("X Y")
NODES = indices(2, 3)
MOMENTS, BASE = moment_system(NODES, 2, 3)
EPS = Q(1, 1000)
H = Q(-81, 686)
CS = Q(9, 14), Q(9, 7)
TARGETS = [R.zero, R(-Q(1, 6)), R(H)+t, R(H)-t]


def coeffs(form):
    form = expand(form)
    return Matrix([(-1)**(i+j)*form.coeff(X, i).coeff(Y, j)/multinomial((i, j))
                   for i, j in NODES])


def setup(c):
    """Weights polynomial in t and the three controls, plus the Newton matrix."""
    lam = c*(1-c)
    cubic = X**3/3 + lam*X*Y**2
    quad = -X**2/2-lam*c*Y**2
    controls = [X**2, X*Y, Y**2]
    cols = [BASE+EPS*coeffs(cubic)]
    cols.extend(EPS*coeffs((1-X-Y)*q) for q in [quad]+controls)
    weights = MOMENTS.inv()*Matrix.hstack(*cols)
    assert min(weights[:, 0]) > 0
    assert [sum(weights[:, j]) for j in range(5)] == [1, 0, 0, 0, 0]
    leading = cubic+quad
    roots = [(0, 0), (1, 0), (c, 1), (c, -1)]
    lift = [R.zero]*3
    jac = Matrix.zeros(9)
    signs = []
    for i, (x, y) in enumerate(roots):
        point = {X: x, Y: y}
        assert R(leading.subs(point)) == R(TARGETS[i].get((0,), 0))
        grad = Matrix([leading.diff(z) for z in (X, Y)])
        assert grad.subs(point) == Matrix.zeros(2, 1)
        hess = grad.jacobian([X, Y]).subs(point)
        signs.append(1 if hess.det() > 0 else -1)
        if not i:
            continue
        lift.extend([R(x), R(y)])
        j = 3+2*(i-1)
        jac[i-1, :3] = Matrix([controls]).subs(point)
        jac[j:j+2, :3] = Matrix(controls).jacobian([X, Y]).T.subs(point)
        jac[j:j+2, j:j+2] = hess
    assert jac[:3, :3].det() == 2*c
    assert jac.det() != 0
    assert signs == ([1, 1, -1, -1] if c < 1 else [-1, 1, -1, -1])
    return weights, lift, jac.inv()


def residual(weights, lift, precision):
    """Return (R-1-10 eps t^3 q_i, gradient R) for R = S^10 product d_i."""
    def mul(a, b):
        return rs_mul(a, b, t, precision)

    def inv(a):
        return rs_series_inversion(a, t, precision)

    parameters = [R.one, t]+[t*f for f in lift[:3]]
    w = [sum((R(a)*v for a, v in zip(row, parameters)), R.zero)
         for row in weights.tolist()]
    assert sum(w, R.zero) == R.one
    errors = [None]*9
    for k in range(4):
        j = 3+2*(k-1)
        x, y = (R.zero, R.zero) if not k else lift[j:j+2]
        den = [1+t*(i*x+l*y) for i, l in NODES]
        rec = [inv(z) for z in den]
        pieces = [mul(m, v) for m, v in zip(w, rec)]
        s = sum(pieces, R.zero)
        value = R.one
        for d in den:
            value = mul(value, mul(s, d))
        grad = []
        for direction in zip(*NODES):
            # Logarithmic derivative times the value.
            derivative = sum((t*m*mul(v, 1-10*mul(p, inv(s)))
                              for m, p, v in zip(direction, pieces, rec)), R.zero)
            grad.append(mul(value, derivative))
        error = value-1-mul(R(10*EPS)*t**3, TARGETS[k])
        if k:
            errors[k-1] = error
            errors[j:j+2] = grad
        else:
            assert not error and not any(grad)
    return errors


def lift_sample(c, degree=8):
    weights, lift, inverse = setup(c)
    for order in range(1, degree+1):
        errors = residual(weights, lift, order+4)
        assert all(all(j == order+3 for (j,) in p) for p in errors)
        rhs = Matrix([Q(p.get((order+3,), 0))/(10*EPS) for p in errors])
        correction = -inverse*rhs
        lift = [f+R(a)*t**order for f, a in zip(lift, correction)]
    assert not any(residual(weights, lift, degree+4))
    print(f"c={c}, implicit Jacobian invertible, objective and scores through "
          f"degree {degree+3} verified at four lifted points.")


def valuation(p, cutoff):
    return min([cutoff]+[j for j, in p if j < cutoff])


def tables(rows, cutoff=24):
    """All projected colengths by exterior products truncated at t^cutoff."""
    result = {}
    for size in range(1, 5):
        for cols in combinations(range(4), size):
            best = cutoff
            for block in combinations(rows, size):
                det = R.zero
                for perm in permutations(cols):
                    term = R.one
                    inversions = 0
                    for j, i in enumerate(perm):
                        inversions += sum(a > i for a in perm[:j])
                        term = rs_mul(term, block[j][i], t, best)
                    det += (-1)**inversions * term
                best = min(best, valuation(det, best))
                if not best:
                    break
            assert best < cutoff
            result[cols] = best
    return result


def trace_tables():
    # Vectors of the exact centered *logarithmic* heights modulo t^24.
    raw = []
    for q in TARGETS:
        u = R(10*EPS)*t**3*q
        raw.append(sum((R(Q((-1)**(j-1), 10*j))*u**j for j in range(1, 8)), R.zero))
    mean = sum(raw, R.zero)*QQ(1, 4)
    h = [p-mean for p in raw]
    assert sum(valuation(a-b, 24) for a, b in combinations(h, 2)) == 19
    powers = [[R.one]*4, h]
    for _ in range(2):
        powers.append([rs_mul(a, b, t, 24) for a, b in zip(powers[-1], h)])

    def transform(rows):
        return [[sum((rs_mul(a, b, t, 24) for a, b in zip(row, col)), R.zero)
                 for col in powers] for row in rows]

    def lattice(c):
        # t^2 O^4 already lies in this span, so analytic lift corrections disappear.
        return [[R.one]*4, [R.zero, t, R(c)*t, R(c)*t],
                [R.zero, R.zero, t, -t], [R.zero, R.zero, t*t, t*t]]

    left, right = map(lattice, CS)
    a, b, both = (tables(rows) for rows in (left, right, left+right))
    assert a == b and all(a[s] == (0, 1, 2, 4)[len(s)-1] for s in a)
    full = tuple(range(4))
    assert both[full] == 3
    d, e, joint = (tables(transform(rows)) for rows in (left, right, left+right))
    assert d[full] == e[full] == 23 and joint[full] == 22
    assert d == e
    print("All 15 projected colengths agree separately, also in trace coordinates.")
    print("Full colengths 4/4 with sum 3, trace colengths 23/23 with sum 22.")


if __name__ == "__main__":
    trace_tables()
    for c in CS:
        lift_sample(c)
