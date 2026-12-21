"""A one-parameter family covering every nonsingular real binary quartic.

The parameters are the center of the fixed nine-entry covariance space.
All sign tests use exact polynomial coefficients over Q. No grid of center
values, sampled quartics or numerical root approximations is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Rational
from math import comb

from d_models import Box
from sympy import QQ, field

K, u = field("u", QQ)
AXIS = (827, -346, 302)
PAIRS = ((-526, 747), (310, 249), (-214, 299))
LEFT, RIGHT = QQ(-1, 2), QQ(2, 25)
CUTS = [(QQ(-49, 100), QQ(-48, 100)), (QQ(-20, 100), QQ(-19, 100)),
        (QQ(7, 100), RIGHT)]


def solve(mat, target):
    """Solve a square system over Q(u) and return the determinant as well."""
    n = len(mat)
    rows = [list(row)+[z] for row, z in zip(mat, target)]
    det = K.one
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        if k != i:
            rows[i], rows[k] = rows[k], rows[i]
            det = -det
        pivot = rows[i][i]
        det *= pivot
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                alpha = rows[j][i]
                rows[j] = [a-alpha*b for a, b in zip(rows[j], rows[i])]
    return [r[-1] for r in rows], det


def calculations():
    rows = [(i, 0) for i in AXIS]+list(PAIRS)
    gamma = [K.one/9]*3+[2*K.one/9]*3
    den = [1+a*u/1000 for a, _ in rows]
    for p in den:
        require_sign(p, LEFT, RIGHT, 1)
    raw = [K(a)/1000/d for (a, _), d in zip(rows, den)]
    X = [a-sum(g*z for g, z in zip(gamma, raw)) for a in raw]
    Z = [(K(b)/1000/d)**2 for (_, b), d in zip(rows, den)]
    mat = list(zip(*[(K.one, x, x*x, z, x**3, x*z) for x, z in zip(X, Z)]))

    def moment(weights, i, j):
        return sum(w*(x**i if i else K.one)*(z**j if j else K.one) for w, x, z in zip(weights, X, Z))

    s, t = moment(gamma, 2, 0), moment(gamma, 0, 1)
    rhs = [K.one, K.zero, K.zero, K.zero,
           -moment(gamma, 3, 0)/3, -moment(gamma, 1, 1)/3]
    lam, det = solve(mat, rhs)
    assert all(sum(a*b for a, b in zip(row, lam)) == f for row, f in zip(mat, rhs))
    weights = [(g+l)/2 for g, l in zip(gamma, lam)]
    assert sum(weights) == 1
    for i, j in [(1, 0), (2, 0), (0, 1), (3, 0), (1, 1)]:
        assert (i+2*j)*moment(weights, i, j) == moment(gamma, i, j)
    h = [g+2*l for g, l in zip(gamma, lam)]
    a = moment(h, 4, 0)/4-s*s/8
    b = 3*moment(h, 2, 1)/2-s*t/4
    c = moment(h, 0, 2)/4-t*t/8
    velocity = 2*a*c*b.diff(u)-b*(a*c).diff(u)
    dd = ((Z[5]-Z[4])/(X[5]-X[4])-(Z[4]-Z[3])/(X[4]-X[3]))/(X[5]-X[3])
    odd = 6*c-b*dd
    return det, weights, a, b, c, velocity, odd


def evaluate(poly, z):
    value = QQ.zero
    for a in poly.to_dense():
        value = value*z+a
    return value


def sign(value):
    return (value > 0)-(value < 0)


def sign_at(poly, z):
    return sign(evaluate(poly, z))


def rational_value(f, z):
    return evaluate(f.numer, z)/evaluate(f.denom, z)


def variations(poly, left, right):
    """Descartes variations after x=(left+right*z)/(1+z)."""
    p = poly.to_dense()
    q = [p[0]]
    for j, a in enumerate(p[1:], 1):
        v = [a*comb(j, k) for k in range(j+1)]
        for k, c in enumerate(q):
            v[k] += left*c
            v[k+1] += right*c
        q = v
    assert q[0] and q[-1]
    signs = [c > 0 for c in q if c]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def count(poly, left, right, depth=0):
    assert left < right and depth < 20
    v = variations(poly, left, right)
    if v <= 1:
        return v
    middle = (left+right)/2
    return count(poly, left, middle, depth+1)+count(poly, middle, right, depth+1)


def require_sign(f, left, right, sign):
    assert count(f.denom, left, right) == count(f.numer, left, right) == 0
    assert sign_at(f.numer, left)*sign_at(f.denom, left) == sign


def verify():
    det, weights, a, b, c, velocity, odd = calculations()
    assert count(det.numer, LEFT, RIGHT) == count(det.denom, LEFT, RIGHT) == 0
    for w in weights:
        require_sign(w, LEFT, RIGHT, 1)
    require_sign(odd, LEFT, RIGHT, -1)
    require_sign(velocity, LEFT, RIGHT, 1)
    for f in (a, b, c):
        assert count(f.denom, LEFT, RIGHT) == 0
    for f, total in [(a, 1), (c, 2)]:
        assert count(f.numer, LEFT, RIGHT) == total
        assert sign_at(f.numer, LEFT)*sign_at(f.denom, LEFT) == 1
    for f, (left, right), sign in zip([c, a, c], CUTS, [1, -1, 1]):
        assert count(f.numer, left, right) == 1
        require_sign(b, left, right, sign)
    disc = b*b-4*a*c
    assert sign_at(disc.numer, LEFT)*sign_at(disc.denom, LEFT) == -1
    assert sign_at(b.numer, LEFT)*sign_at(b.denom, LEFT) == 1
    print("Six positive group masses and full rank on [-1/2,2/25].")
    print("Three simple crossings C,A,C, with signs of B equal to +,-,+.")
    print("Even velocity positive and odd determinant factor negative throughout.")
    print("Numerator degrees (A,B,C,velocity,odd)",
          [z.numer.degree() for z in (a, b, c, velocity, odd)])
    return weights, a, b, c


def compare_ratio(numerator, positive, target):
    """Compare numerator/(2 sqrt(positive)) to a rational, without rounding."""
    assert positive > 0
    s = sign(numerator)
    if s != sign(target):
        return sign(s-sign(target))
    return s*sign(numerator**2-4*target**2*positive)


def enclose(f, interval):
    # Use the same rational normalization for both polynomials. The raw
    # denominator coefficients may exceed the fixed-point precision.
    scale = max(map(abs, f.denom.to_dense()))

    def horner(poly):
        v = Box.bound(0)
        for c in poly.to_dense():
            c = c/scale
            v = v*interval+Rational(int(c.numerator), int(c.denominator))
        return v
    return horner(f.numer)/horner(f.denom)


def inverse(family, parameter, data, steps=120):
    """Enclose the unique center on the indicated nonsingular branch.

    The target forms are A*(x^4+2b x^2 y^2+y^4) for definite or four
    real lines, and x^4+2b x^2 y^2-y^4 for two real lines.
    A is positive for 'positive', negative for 'negative' and 'four'.
    """
    if family not in ("positive", "negative", "two", "four"):
        raise ValueError("Unknown family")
    b0 = Rational(parameter)
    if family in ("positive", "negative") and b0 <= 1:
        raise ValueError("Use the definite chart with b > 1")
    if family == "four" and b0 >= -1:
        raise ValueError("Use b < -1 for four real lines")
    target = QQ(b0.numerator, b0.denominator)
    weights, a, b, c = data
    if family == "positive":
        left, right = LEFT, CUTS[0][1]
    elif family == "two":
        left, right = CUTS[0][0], CUTS[1][1]
    else:
        left, right = CUTS[1][0], RIGHT

    def after(z):
        x, h, y = [rational_value(f, z) for f in (a, b, c)]
        if family == "positive":
            return y <= 0 or compare_ratio(h, x*y, target) >= 0
        if family == "two":
            return x <= 0 or (y < 0 and compare_ratio(h, -x*y, target) <= 0)
        return y >= 0 or (x < 0 and compare_ratio(-h, x*y, target) <= 0)

    assert not after(left) and after(right)
    for _ in range(steps):
        middle = (left+right)/2
        if after(middle):
            right = middle
        else:
            left = middle
    assert not after(left) and after(right)
    lo = Rational(int(left.numerator), int(left.denominator))
    hi = Rational(int(right.numerator), int(right.denominator))
    interval = Box.bound(lo, hi)
    answer = []
    for j, ((x, y), w) in enumerate(zip([(i, 0) for i in AXIS]+list(PAIRS), weights)):
        multiplicity = 1 if j < 3 else 2
        value = 1+interval*Rational(x, 1000)
        observation = enclose(w, interval)*value*9/multiplicity
        assert observation.sign() == value.sign() == 1
        for y0 in ([y] if multiplicity == 1 else [y, -y]):
            answer.append((x, y0, value, observation))
    return lo, hi, answer


def display(z, places=15):
    """An outward decimal enclosure."""
    den = 10**places
    lo, hi = z.lo*den//Box.unit, -(-z.hi*den//Box.unit)
    def dec(a):
        sign = "-" if a < 0 else ""
        return f"{sign}{abs(a)//den}.{abs(a)%den:0{places}d}"
    return f"[{dec(lo)}, {dec(hi)}]"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("family", nargs="?", choices=["positive", "negative", "two", "four"])
    parser.add_argument("b", nargs="?", help="rational coefficient parameter in the chart")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    data = verify()
    if args.family is None:
        for family, b in [("positive", "3/2"), ("negative", "2"), ("two", "0"),
                          ("two", "-1/2"), ("two", "7"), ("four", "-4")]:
            inverse(family, b, data)
        print("Six inverse brackets and 54 positive observed coordinates certified.")
    else:
        if args.b is None:
            parser.error("supply the rational coefficient b")
        lo, hi, sample = inverse(args.family, args.b, data)
        print(f"Center u in [{lo}, {hi}]")
        print("1000 times slopes | center variance | observed variance")
        for x, y, v, w in sample:
            print(f"({x}, {y}) | {display(v)} | {display(w)}")
