"""Numerical inverse for fully feasible covariance pencils. Requires mpmath.

Examples
    python3 pencil_solver.py locations -0.5 0 0.5
    python3 pencil_solver.py heights 0.1 0.1 0.2 0.2

The list order is increasing critical direction, or consecutive absolute
height gaps. In height mode the profile is divided by the sample size.
All data are printed with a residual. This is not an interval certificate.
"""
from argparse import ArgumentParser
from mpmath import mp


def layout(m, groups=None):
    groups = groups or [1]*m
    if len(groups) != m or min(groups) <= 0:
        raise ValueError(f"expected {m} positive group sizes")
    n = sum(groups)
    return [1-mp.mpf(groups[i//2])/n if i%2 == 0 else -mp.one
            for i in range(2*m-1)]


def direction_data(theta):
    """The interior hyperbolic nodes give slopes and group masses."""
    z = [-mp.one, *map(mp.tanh, theta), mp.one]
    x, y = z[::2], z[1::2]
    w = [mp.fprod(a-b for b in y) / mp.fprod(a-b for b in x if b != a) for a in x]
    if min(w) <= 0 or abs(mp.fsum(w)-1) > mp.eps**mp.mpf("0.45"):
        raise ArithmeticError("unstable partial fractions, increase precision")
    return x, w


def norm(v):
    return max(abs(t) for t in v)


def correct(value_jac, x, ordered, tol):
    """Damped Newton step on one branch with a strict ordering guard."""
    for _ in range(50):
        f, jac = value_jac(x)
        err = norm(f)
        if err <= tol:
            return x
        step = mp.lu_solve(jac, -f)
        for j in range(55):
            y = x + step / (2**j)
            if ordered(y) and norm(value_jac(y)[0]) < err:
                x = y
                break
        else:
            raise ArithmeticError("Newton step lost the ordered branch")
    raise ArithmeticError("Newton iteration failed to converge")


def increasing(v):
    return all(a < b for a, b in zip(v, list(v)[1:]))


def locations(roots, groups=None):
    """Return interior node coordinates theta for the specified v roots."""
    d = len(roots)
    if not d % 2 or not all(-1 < r < 1 for r in roots):
        raise ValueError("use an odd number of directions in (-1,1)")
    m = (d+3)//2
    target, initial = layout(m, groups), layout(m)
    # At the collapsed configuration use Chebyshev nodes.
    c = mp.cospi(mp.one/(2*m))
    even = [-mp.cospi(mp.mpf(2*j+1)/(2*m))/c for j in range(m)]
    odd = [-mp.cospi(mp.mpf(2*j+1)/(2*m-2))/c for j in range(m-1)]
    start = sorted(even[1:-1]+odd)
    v = mp.matrix(start)

    def system(t, x):
        z = [-mp.one, *x, mp.one]
        weights = [a*(1-t)+t*b for a, b in zip(initial, target)]
        direction = [t*r for r in roots]

        def residual(i):
            a = z[i]
            return (mp.fsum(mp.log1p(-r*a) for r in direction) - mp.log(abs(weights[i]))
                    - mp.fsum(mp.log(abs(a-b)) for j, b in enumerate(z) if i != j))

        def deriv(i, j):
            if i != j:
                return 1/(z[i]-z[j])
            return (-mp.fsum(r/(1-r*z[i]) for r in direction)
                    -mp.fsum(1/(z[i]-b) for k, b in enumerate(z) if i != k))

        ref = residual(0)
        f = mp.matrix([residual(i)-ref for i in range(1, d+1)])
        jac = mp.matrix([[deriv(i, j)-deriv(0, j) for j in range(1, d+1)]
                         for i in range(1, d+1)])
        return f, jac

    tol = mp.eps**mp.mpf("0.64")
    t, step = mp.zero, mp.one
    while t < 1:
        end = min(t+step, mp.one)
        try:
            v = correct(lambda x: system(end, x), v,
                        lambda x: increasing([-1, *x, 1]), tol)
        except ArithmeticError:
            step /= 2
            if step < mp.mpf("1e-7"):
                raise
            continue
        t, step = end, min(2*step, 1-end)
    return list(map(mp.atanh, v))


def profile(u, theta, weights):
    """Profile up to an additive constant, derivative and second derivative."""
    sig = [mp.tanh(u-t) for t in theta]
    deriv = -weights[0] + weights[-1] - mp.fdot(weights[1:-1], sig)
    value = (-weights[0]+weights[-1])*u - mp.fdot(
        weights[1:-1], [mp.log(mp.cosh(u-t)) for t in theta])
    curvature = -mp.fdot(weights[1:-1], [1-v*v for v in sig])
    return value, deriv, curvature


def heights(gaps, groups=None):
    """Solve positive height gaps by continuation from equally spaced roots."""
    d = len(gaps)+1
    if not d % 2 or not all(g > 0 for g in gaps):
        raise ValueError("use an even number of strictly positive gaps")
    weights = layout((d+3)//2, groups)
    u0 = [mp.mpf(i-(d-1)//2) for i in range(d)]
    theta0 = locations(list(map(mp.tanh, u0)), groups)
    start = [profile(u, theta0, weights)[0] for u in u0]
    base = [abs(b-a) for a,b in zip(start, start[1:])]
    if d == 1:
        return u0, theta0
    # Simultaneously impose criticality, mean zero and the gap equations.
    def system(t, x):
        u, th = list(x)[:d], list(x)[d:]
        vals = [profile(v, th, weights) for v in u]
        f, jac = mp.matrix(2*d, 1), mp.matrix(2*d, 2*d)
        sig = [[mp.tanh(v-a) for a in th] for v in u]
        for i in range(d):
            f[i], jac[i,i] = vals[i][1], vals[i][2]
            for j in range(d):
                jac[i,d+j] = weights[j+1]*(1-sig[i][j]**2)
            jac[2*d-1,i] = 1
        for i in range(d-1):
            h = mp.exp((1-t)*mp.log(base[i])+t*mp.log(gaps[i]))
            f[d+i] = vals[i+1][0]-vals[i][0]-(-1)**i*h
            jac[d+i,i], jac[d+i,i+1] = -vals[i][1], vals[i+1][1]
            for j in range(d):
                jac[d+i,d+j] = weights[j+1]*(sig[i+1][j]-sig[i][j])
        f[2*d-1] = mp.fsum(u)
        return f, jac

    x = mp.matrix(u0+theta0)
    tol = mp.eps**mp.mpf("0.54")*min(1, min(gaps))
    t, step = mp.zero, mp.one
    while t < 1:
        end = min(t+step, mp.one)
        try:
            x = correct(lambda v: system(end, v), x,
                        lambda v: increasing(list(v)[:d]) and increasing(list(v)[d:]), tol)
        except ArithmeticError:
            step /= 2
            if step < mp.mpf("1e-6"):
                raise
            continue
        t, step = end, min(2*step, 1-end)
    return list(x)[:d], list(x)[d:]


def verify(u, theta, groups=None, gaps=None):
    x, w = direction_data(theta)
    gamma = layout(len(x), groups)[::2]
    actual, errors = [], [abs(mp.fsum(w)-1)]
    for s in u:
        v = mp.tanh(s)
        r = mp.fsum(mass/(1-node*v) for node, mass in zip(x,w))
        # Direct profile derivative in v, evaluated from observed masses.
        errors.append(abs(mp.fsum(mass*node/(1-node*v)**2 for node,mass in zip(x,w))/r
                          -mp.fsum((1-g)*node/(1-node*v) for node,g in zip(x,gamma))))
        actual.append(mp.log(r) + mp.fsum((1-g)*mp.log1p(-node*v) for node,g in zip(x,gamma)))
    if gaps is not None:
        errors += [abs(abs(b-a)-g) for a,b,g in zip(actual, actual[1:], gaps)]
    if max(errors) > mp.eps**mp.mpf("0.29"):
        raise ArithmeticError("direct profile check failed, increase --digits")
    return max(errors)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["locations", "heights"])
    ap.add_argument("values", nargs="+")
    ap.add_argument("--groups", nargs="+", type=int)
    ap.add_argument("--digits", default=60, type=int)
    args = ap.parse_args()
    if args.digits < 30:
        ap.error("use at least 30 digits")
    mp.dps = args.digits
    values = list(map(mp.mpf,args.values))
    try:
        if args.mode == "locations":
            th = locations(values, args.groups)
            u = sorted(map(mp.atanh,values))
            err = verify(u, th, args.groups)
        else:
            u, th = heights(values, args.groups)
            err = verify(u, th, args.groups, values)
    except (ZeroDivisionError, ValueError, ArithmeticError) as exc:
        ap.error(f"{exc}. If conditioning is poor, raise --digits.")
    x,w = direction_data(th)
    for tag,data in (("slopes", x), ("group masses", w), ("critical directions", list(map(mp.tanh,u)))):
        print(tag, mp.nstr(data, min(24,mp.dps//2)))
    print("maximum absolute residual",mp.nstr(err,6))


if __name__ == "__main__":
    main()
