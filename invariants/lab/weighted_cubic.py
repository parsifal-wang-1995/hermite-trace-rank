"""Certify three analytic arcs for all real J_10 classes in a ten-entry model.

Only the 39 starting numbers and the rational subdivision below are needed.
Taylor coefficients and inverse series are predictors. The proof uses the
full residual polynomials over complex disks, a uniform inverse bound and
the real signs of the modulus velocity. All inequalities use Arb balls.
Run with --verbose for individual disks and endpoint bounds. For selected
targets, an independent interval contraction checks the full Taylor series
and a quotient minor through degree six. This optional inverse has fixed
precision and may fail to certify very ill-conditioned rational inputs.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import atan2

from flint import arb as R, arb_mat as Matrix, arb_poly as Poly, arb_series as Series, ctx

from exceptional_centers import (SHAPE10, Box, Dual, absolute, check_unfolding,
                                 decimal_box, dot, expansion, inverse, matmul,
                                 middle, round_to)


ORDER = 32
INV_ORDER = 6
# Each arc uses parameters in units of 1/1000. The free parameter is u on
# U and q on T,S. On S the two state coordinates are interchanged first.
KNOTS = {
    "U": [-795, -787, -779, -771, -763, -755, -747, -739, -731, -725, -719,
          -713, -707, -703, -700, -697, -694, -692, -690, -688],
    "T": list(range(-900, -579, 32)),
    "S": list(range(30, 301, 15)),
}
# First ten numbers are individual weights. Last three are u,v,q.
SEEDS = {
    "U": [342985018, 2103237125, 1132457413, 1365616121, 15037865, 10876561,
          533050891, 2895310114, 720463164, 880965729, -7910000000, 2397625049, -804995517],
    "T": [5131985, 266594864, 665734014, 969778628, 26136654, 244821306,
          3470028006, 1317168625, 1545113616, 1489492301, -226037980, 2136436689, -8840000000],
    "S": [43060123, 219516758, 894332856, 907515210, 84514318, 73896137,
          3131885708, 1106778179, 1721987125, 1816513586, 921244737, 288326131, 375000000],
}
LOW = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2),
       (2, 1), (1, 2), (0, 3), (1, 3), (0, 4), (0, 5))
HIGH = ((3, 0), (2, 2), (1, 4), (0, 6))
assert sorted(LOW+HIGH) == [(i, j) for i in range(4) for j in range(7-2*i)]


def parameter(chart):
    return 10 if chart == "U" else 12


def slopes():
    return ([R(a)/1000 for a, _ in SHAPE10], [R(b)/1000 for _, b in SHAPE10])


def system(z, chart, jacobian=False, cubic=False):
    """Evaluate the 22 polynomial equations, or the four leading coefficients.

    The extra coordinates h_i satisfy h_i(1+a_i u+b_i v)=1. The derivative
    is taken in all but the free parameter. 'z' may contain formal series,
    real balls or full polynomials. No rational function of z is used.
    """
    w, h = z[:10], z[13:]
    u, v, q = z[10:13]
    A, B = slopes()
    a, b = (B, A) if chart == "S" else (A, B)
    zero = q*0
    den = [1+r*u+s*v for r, s in zip(A, B)]
    direction = [y+q*x for x, y in zip(a, b)]
    raw_x = [r*t for r, t in zip(a, h)]
    raw_y = [r*t for r, t in zip(direction, h)]
    tenth = R(1)/10
    mx, my = sum(raw_x)*tenth, sum(raw_y)*tenth
    X, Y = [r-mx for r in raw_x], [r-my for r in raw_y]
    M, G, J = {}, {}, {}
    cols = {(0, 0): [zero+1]*10}
    for i, j in LOW+HIGH:
        if j:
            cols[i, j] = [r*y for r, y in zip(cols[i, j-1], Y)]
        elif i:
            cols[i, j] = [r*x for r, x in zip(cols[i-1, j], X)]
        t = cols[i, j]
        M[i, j] = sum(t)*tenth
        k = i+j
        G[i, j] = sum(m*r for m, r in zip(w, t))-(M[i, j]*(R(1)/k) if k else 1)
        if not jacobian or (i, j) in HIGH:
            continue

        def centered_derivative(exponent, previous):
            if not exponent:
                return [zero]*10
            values = [exponent*(m-tenth/k)*p for m, p in zip(w, cols[previous])]
            mean = sum(values)*tenth
            return [y-mean for y in values]

        dx = centered_derivative(i, (i-1, j))
        dy = centered_derivative(j, (i, j-1))
        J[i, j] = [r*x+t*y for r, x, t, y in zip(dx, a, dy, direction)]
        J[i, j].append(sum(c*d for c, d in zip(dy, raw_x)))

    s, t, l, g = M[0, 2], M[1, 1], M[0, 3], M[0, 4]
    G[1, 3] -= s*t*(R(1)/8)
    G[0, 4] -= s*s*(R(1)/8)
    G[0, 5] -= s*l*(R(1)/6)
    if cubic:
        return (-G[3, 0],
                6*G[2, 2]-M[2, 0]*s*(R(1)/4)-t*t*(R(1)/2),
                -5*G[1, 4]+s*M[1, 2]*(R(1)/2)+t*l*(R(1)/3),
                G[0, 6]-g*s*(R(1)/8)-l*l*(R(1)/18)-s*s*s*(R(1)/48))

    result = [G[key] for key in LOW]+[d*r-1 for d, r in zip(den, h)]
    if not jacobian:
        return result
    # Derivatives of M_02, M_11, M_03 with respect to h_i and then q.
    ds = [r*y*(R(1)/5) for r, y in zip(direction, Y)]+[sum(c*d for c, d in zip(X, Y))*(R(1)/5)]
    dt = [(r*y+t*x)*tenth for r, y, t, x in zip(a, Y, direction, X)]+[M[2, 0]]
    dl = [3*r*(y*y-s)*tenth for r, y in zip(direction, Y)]
    dl.append(3*M[1, 2])
    for j, (e, f, g) in enumerate(zip(ds, dt, dl)):
        J[1, 3][j] -= (e*t+s*f)*(R(1)/8)
        J[0, 4][j] -= s*e*(R(1)/4)
        J[0, 5][j] -= (s*g+l*e)*(R(1)/6)
    deriv = [cols[key]+[zero, zero, J[key][10]]+J[key][:10] for key in LOW]
    for i in range(10):
        deriv.append([zero]*10+[A[i]*h[i], B[i]*h[i], zero]
                     +[den[i] if i == j else zero for j in range(10)])
    for row in deriv:
        row.pop(parameter(chart))
    return result, deriv


def initial(chart):
    z = [R(x)/10**10 for x in SEEDS[chart]]
    u, v = z[10:12]
    return z+[1/(1+a*u+b*v) for a, b in zip(*slopes())]


def check_derivatives(chart):
    """Cross-check each Jacobian column by formal directional evaluation."""
    z = initial(chart)
    _, jac = system(z, chart, jacobian=True)
    for j in range(22):
        col = j+(j >= parameter(chart))
        args = [Series([c, int(i == col)], prec=2) for i, c in enumerate(z)]
        for value, row in zip(system(args, chart), jac):
            diff = value[1]-row[j]
            assert 0 in diff and abs(diff) < R("1e-54")


def column(aa):
    return Matrix([[x] for x in aa])


def predictor(seed, chart, center, radius):
    """Construct a polynomial of degree 32 by solving formal coefficients."""
    idx = parameter(chart)
    z = list(seed)
    z[idx] = center
    for _ in range(7):
        F, J = system(z, chart, jacobian=True)
        dz = Matrix(J).solve(column(F)).entries()
        dz.insert(idx, R(0))
        z = [(a-b).mid() for a, b in zip(z, dz)]
        z[idx] = center
    inverse = Matrix(system(z, chart, jacobian=True)[1]).inv().mid()
    zz = [[a] for a in z]
    for k in range(1, ORDER+1):
        zz[idx].append(radius if k == 1 else R(0))
        p = [Series(row, prec=k+1) for row in zz]
        F = system(p, chart)
        dy = (-inverse*column([f[k] for f in F])).mid().entries()
        for j, b in enumerate(dy):
            zz[j+(j >= idx)].append(b)
    return [Poly(row) for row in zz]


def bound(values):
    bounds = [x.upper() for x in values]
    assert bounds and all(x.is_finite() for x in bounds)
    return max(bounds)


def norm(f, start=0):
    return sum(map(abs, f.coeffs()[start:]), R(0))


def matnorm(mat):
    return bound(sum(map(abs, row), R(0)) for row in mat.tolist())


def inverse_bound(jac):
    """Certify ||J(t)^-1|| < 10^6 for every complex |t|<=1."""
    n = len(jac)
    T = [Matrix([[p[k] for p in row] for row in jac]) for k in range(INV_ORDER+1)]
    head = T[0].inv().mid()
    C = [head]
    for i in range(1, INV_ORDER+1):
        C.append((-head*sum((T[j]*C[i-j] for j in range(1, i+1)), Matrix(n, n))).mid())

    # Coefficient sums bound the product error for the actual polynomial
    # Jacobian. The high degrees are included via row sums on each tail.
    scale = [matnorm(c) for c in C]
    tail = [bound(sum(norm(p, k+1) for p in row) for row in jac)
            for k in range(INV_ORDER+1)]
    identity = Matrix(n, n)
    for i in range(n):
        identity[i, i] = 1
    delta = R(0)
    for i in range(INV_ORDER+1):
        term = sum((T[j]*C[i-j] for j in range(i+1)), Matrix(n, n))
        if not i:
            term -= identity
        delta += matnorm(term)+scale[i]*tail[INV_ORDER-i]
    assert sum(scale) < 500000 and delta < R(1)/2
    return delta


def velocity(polys, chart):
    """Interval tests of a and 2P Q' - 3Q P' on [-4/5,4/5]."""
    abcd = system(polys, chart, cubic=True)
    deriv = [x.derivative() for x in abcd]
    error = R(0, R("1e-15"))

    def invariants(t):
        a, b, c, d = [x(t)+error for x in abcd]
        a1, b1, c1, d1 = [x(t)+error for x in deriv]
        P = 3*a*c-b*b
        Q = 27*a*a*d-9*a*b*c+2*b**3
        p1 = 3*(a*c1+a1*c)-2*b*b1
        q1 = 27*a*(2*a1*d+a*d1)-9*(a1*b*c+a*b1*c+a*b*c1)+6*b**2*b1
        return a, P, Q, 2*P*q1-3*Q*p1

    def verify(left, right, depth=0):
        a, p, q, velocity = invariants(left.union(right))
        sector = p > 0 if chart == "U" else (p < 0 or (q > 0 if chart == "T" else q < 0))
        if abs(a) > 0 and velocity > 0 and sector:
            return 1
        assert depth < 14
        mid = (left+right)/2
        return verify(left, mid, depth+1)+verify(mid, right, depth+1)

    g = R(4)/5
    parts = verify(-g, g)
    return invariants(-g)[1:3], invariants(g)[1:3], parts


def endpoint(chart, start, point):
    P, Q = point
    assert abs(P) > 0
    ratio = Q/(2*abs(P)*abs(P).sqrt())
    if chart == "U":
        assert P > 0 and (ratio < -R(3)/2 if start else ratio > R(4)/5)
    elif chart == "T":
        assert (P > 0 and 0 < ratio < R(4)/5) if start else (P < 0 and ratio < 0)
    else:
        assert (P < 0 and ratio > 0) if start else (P > 0 and -R(3)/2 < ratio < 0)
    return ratio


def verify_arc(chart, verbose=False):
    check_derivatives(chart)
    knots = [R(a)/1000 for a in KNOTS[chart]]
    g = R(4)/5
    seed = initial(chart)
    pieces = 0
    paths = []
    previous = None
    for k, (left, right) in enumerate(zip(knots, knots[1:])):
        center, radius = (left+right)/2, 5*(right-left)/8
        p = predictor(seed, chart, center, radius)
        paths.append(p)
        assert all(norm(f) < 1 for f in p[:13])
        assert all(norm(f) < 6 for f in p[13:])
        assert all(f[0]-norm(f, 1) > R("1e-9") for f in p[:10]+p[13:])
        F, J = system(p, chart, jacobian=True)
        residual = bound(norm(f) for f in F)
        assert residual < R("1e-36")
        defect = inverse_bound(J)
        if previous is not None:
            gap = bound(abs(a-b(-g)) for a, b in zip(previous, p))
            assert gap < R("1e-27")
        previous = [f(g) for f in p]
        first, last, tests = velocity(p, chart)
        pieces += tests
        if not k:
            start = endpoint(chart, True, first)
        if k+2 < len(knots):
            # Extrapolation is only for the initial guess at the next center.
            t = ((right+knots[k+2])/2-center)/radius
            seed = [f(t).mid() for f in p]
        if verbose:
            print(chart, k+1, "residual", residual, "inverse defect", defect, flush=True)
    end = endpoint(chart, False, last)
    print(chart, len(knots)-1, "disks,", pieces, "real sign intervals.")
    print("  Endpoint ratios", start, end, flush=True)
    return paths


def invariants(a, b, c, d):
    return 3*a*c-b*b, 27*a*a*d-9*a*b*c+2*b**3


def select(p, q):
    """Choose a chart whose endpoints straddle the target."""
    if p < 0:
        return "T" if q >= 0 else "S"
    if not p:
        return "T" if q > 0 else "S"
    if q > 0 and 25*q*q > 64*p**3:
        return "T"
    if q < 0 and q*q > 9*p**3:
        return "S"
    return "U"


def guess(chart, paths, p, q):
    """Float angles give only a Newton seed. No sign proof depends on them."""
    def angle(x, y):
        s = 1 if chart == "U" else -1
        return atan2(s*float(y), s*2*float(x)*abs(float(x))**0.5)

    target = angle(p, q)
    left, right = 0., float(len(paths))
    for _ in range(47):
        t = (left+right)/2
        i = min(int(t), len(paths)-1)
        z = [f((t-i-.5)*1.6) for f in paths[i]]
        value = angle(*invariants(*system(z, chart, cubic=True)))
        if value < target:
            left = t
        else:
            right = t
    return [Q(str(float(v))) for v in z[:13]]


def direct(chart, z, p, q):
    """Recompute the full likelihood expansion from the original ten rows."""
    w = z[:10]
    u, v, t = z[10:]
    den = [1+Q(a, 1000)*u+Q(b, 1000)*v for a, b in SHAPE10]
    rows = [(b, a) if chart == "S" else (a, b) for a, b in SHAPE10]
    X = [Q(a, 1000)/d for (a, _), d in zip(rows, den)]
    Y = [(Q(b, 1000)+t*Q(a, 1000))/d for (a, b), d in zip(rows, den)]
    X = [x-sum(X)/10 for x in X]
    Y = [y-sum(Y)/10 for y in Y]
    data = X, Y, [2*wi-Q(1, 10) for wi in w]
    jet = expansion(data, 6)
    eq = [sum(w)-1, dot(w, X), dot(w, Y)]
    eq.extend(jet[i, j] for i, j in jet if 2*i+j < 6)
    a, b, c, d = (jet[3-i, 2*i] for i in range(4))
    H, K = invariants(a, b, c, d)
    eq.append(H if not p else K if not q else H**3*q**2-K**2*p**3)
    assert len(eq) == len(z) == 13
    return eq, data, (a, H, K), den


def solve_target(chart, seed, p, q):
    """Rational contraction for a single target, independent of the arc proof."""
    def evaluate(point, r=Q(0)):
        z = [Dual(Box.bound(v-r, v+r), [int(i == j) for j in range(13)])
             for i, v in enumerate(point)]
        eq, data, terms, den = direct(chart, z, p, q)
        return [e.value for e in eq], [e.gradient for e in eq], data, terms, den

    for _ in range(4):
        vals, J, *_ = evaluate(seed)
        inv = inverse([[middle(x) for x in row] for row in J])
        seed = [round_to(a-dot(row, list(map(middle, vals))), 72) for a, row in zip(seed, inv)]
    r = Q(1, 10**34)
    vals, J, *_ = evaluate(seed)
    inv = inverse([[middle(x) for x in row] for row in J])
    _, deriv, data, (a, H, K), den = evaluate(seed, r)
    defect = max(sum(absolute(v-int(i == j)) for j, v in enumerate(row))
                 for i, row in enumerate(matmul(inv, deriv)))
    error = max(absolute(dot(row, vals)) for row in inv)
    assert defect*r+error < r
    assert a.value.sign()
    for h, x in [(H, p), (K, q)]:
        if x:
            assert h.value.sign() == (1 if x > 0 else -1)
    check_unfolding([[x.value for x in row] for row in data], 6)
    sample = []
    for h, w in zip(den, seed[:10]):
        obs = 10*h.value*Box.bound(w-r, w+r)
        assert h.value.sign() == obs.sign() == 1
        sample.append((h.value, obs))
    return sample


def reconstruct(target, paths, verbose):
    a, b, c, d = map(Q, target)
    p, q = invariants(a, b, c, d)
    if not a or 4*p**3+q*q == 0:
        raise ValueError("Use a nonzero leading coefficient and three distinct complex roots.")
    chart = select(p, q)
    seed = guess(chart, paths[chart], p, q)
    sample = solve_target(chart, seed, p, q)
    print(chart, "independent contraction and rank 28 through degree six for",
          *map(str, target), flush=True)
    if verbose:
        print("1000 times slopes | center variance | observed variance")
        for (x, y), (h, w) in zip(SHAPE10, sample):
            print(f"({x}, {y}) | {decimal_box(h)} | {decimal_box(w)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--target", nargs=4, type=Q, metavar=("a", "b", "c", "d"),
                        help="four rational coefficients in x^3, x^2 y^2, x y^4, y^6")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    ctx.prec, ctx.cap = 214, ORDER+1
    paths = {chart: verify_arc(chart, args.verbose) for chart in ("U", "T", "S")}
    print("All real J_10 classes covered with full unfolding rank.")
    if args.target:
        reconstruct(args.target, paths, True)
    else:
        for target in [(1, 0, 1, 0), (1, 0, -1, 0), (1, 0, 0, 1),
                       (1, 0, 0, -1), (1, 0, 1, -2), (1, -2, 4, 5)]:
            reconstruct(target, paths, args.verbose)
