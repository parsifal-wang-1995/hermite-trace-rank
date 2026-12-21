"""An eleven-entry rational model through Milnor number ten.

Use exact polynomials for the two continuous constructions. For an X_{1,1}
inverse pass the signs of the coefficients of y^4 and x^2 y^2, in this
order, and a positive rational coefficient of x^5. Example: "pn 3/7".
See exceptional_centers.py for the four other centers of this model.
"""
from argparse import ArgumentParser
from fractions import Fraction

from d_models import Box
from exceptional_centers import SHAPE11
from quartic_family import (K, QQ, count, display, enclose, rational_value,
                            require_sign, sign, solve, u)

AXIS = (-892, -42, 764)
PAIRS = ((-1000, 965), (-620, 566), (469, 784), (1000, 1000))
GROUPS = [(a, 0) for a in AXIS]+list(PAIRS)
# Endpoints and root isolations in units of 1/1000. Each row has three
# crossings, with B=0 in the middle and D=0 or C=0 on its two sides.
CUTS = {
    "p": ((-24, -21), (67, 69), (140, 143)),
    "n": ((267, 270), (298, 301), (403, 406)),
}


def model():
    assert sorted(SHAPE11) == sorted((a, y) for a, b in GROUPS
                                     for y in ([b, -b] if b else [0]))
    den = [1+a*u/1000 for a, _ in GROUPS]
    g = [K.one/11]*3+[2*K.one/11]*4
    raw = [K(a)/1000/d for (a, _), d in zip(GROUPS, den)]
    mean = sum(x*w for x, w in zip(raw, g))
    X = [x-mean for x in raw]
    Z = [(K(b)/1000/d)**2 for (_, b), d in zip(GROUPS, den)]
    mat = list(zip(*[(K.one, x, x*x, z, x*z, x**3, x**4, x*x*z, z*z)
                     for x, z in zip(X, Z)]))

    def moment(weights, i, j):
        return sum(w*(x**i if i else K.one)*(z**j if j else K.one)
                   for w, x, z in zip(weights, X, Z))

    def M(i, j):
        return moment(g, i, j)

    s, t = M(2, 0), M(0, 1)
    rhs = [K.one, K.zero, s/2, t/2, M(1, 1)/3, M(3, 0)/3,
           M(4, 0)/4+s*s/8, M(2, 1)/4+s*t/24, M(0, 2)/4+t*t/8]

    def solve_set(ids):
        weights, det = solve([mat[i] for i in ids], [rhs[i] for i in ids])
        assert all(sum(a*b for a, b in zip(mat[i], weights)) == rhs[i] for i in ids)
        return weights, det

    w, first = solve_set(range(7))
    B = 6*(moment(w, 2, 1)-rhs[7])
    C = moment(w, 0, 2)-rhs[8]
    D = M(5, 0)/5-moment(w, 5, 0)+s*M(3, 0)/6
    velocity = 4*B*C*D.diff(u)+5*B*C.diff(u)*D-10*B.diff(u)*C*D
    v, second = solve_set([0, 1, 2, 3, 4, 5, 7])
    h = moment(v, 0, 2)-rhs[8]
    c = M(1, 2)-5*moment(v, 1, 2)+M(1, 1)*t/2
    _, third = solve_set([0, 1, 2, 3, 4, 5, 8])
    _, odd = solve([line[3:] for line in mat[:4]], [K.one]*4)
    return den, odd, (w, first, B, C, D, velocity), (v, second, h, c, third)


def q(a):
    return QQ(a, 1000)


def check_roots(f, left, right, cuts, first_sign):
    assert count(f.denom, left, right) == 0
    assert count(f.numer, left, right) == len(cuts)
    assert sign(rational_value(f, left)) == first_sign
    last = left
    for a, b in cuts:
        assert last <= q(a) < q(b) <= right
        assert count(f.numer, q(a), q(b)) == 1
        last = q(b)


def verify():
    den, odd, (w, first, B, C, D, velocity), (v, second, h, c, third) = model()
    for d in den:
        require_sign(d, q(-24), q(406), 1)
    require_sign(odd, q(-24), q(406), -1)
    for key, (a, b, e) in CUTS.items():
        s = 1 if key == "p" else -1
        left, right = q(a[0]), q(e[1])
        for f in w:
            require_sign(f, left, right, 1)
        require_sign(first, left, right, -1)
        require_sign(velocity, left, right, s)
        check_roots(B, left, right, [b], -s)
        check_roots(C, left, right, [] if s == 1 else [a, e], 1)
        check_roots(D, left, right, [a, e] if s == 1 else [], 1)
        print("X path", key, "positive and regular, crossings", "D B D" if s == 1 else "C B C")
    left, right = q(234), q(236)
    for f in v:
        require_sign(f, left, right, 1)
    for f in [second, third, c]:
        require_sign(f, left, right, -1)
    check_roots(h, left, right, [(234, 236)], 1)
    print("J path has a simple crossing and both even determinants and the odd minor are nonzero.")
    print("Numerator degrees (B,C,D,velocity,h,c)",
          [f.numer.degree() for f in (B, C, D, velocity, h, c)])
    return w, B, C, D


def inverse(signs, coefficient, data, steps=120):
    """Bisect using the fourth power of the modulus on a monotone arc."""
    w, B, C, D = data
    target = Fraction(coefficient)
    if target <= 0:
        raise ValueError("The normalized fifth coefficient must be positive.")
    t = QQ(target.numerator, target.denominator)
    a, b, e = CUTS[signs[0]]
    # t runs from zero to infinity on the first arc and back on the second.
    increasing = signs[0] != signs[1]
    left, right = (q(a[0]), q(b[1])) if increasing else (q(b[0]), q(e[1]))
    s = 1 if signs[0] == "p" else -1

    def after(z):
        x, y, h = [rational_value(f, z) for f in (B, C, D)]
        if increasing:
            if s*x >= 0:
                return True
            if s*y <= 0 or s*h >= 0:
                return False
        else:
            if s*x <= 0:
                return False
            if s*y <= 0 or s*h >= 0:
                return True
        delta = h**4*abs(y)**5-t**4*x**10
        return delta >= 0 if increasing else delta <= 0

    assert not after(left) and after(right)
    for _ in range(steps):
        mid = (left+right)/2
        if after(mid):
            right = mid
        else:
            left = mid
    assert not after(left) and after(right)
    interval = Box.bound(Fraction(left.numerator, left.denominator),
                         Fraction(right.numerator, right.denominator))
    assert [enclose(f, interval).sign() for f in (C, B)] == [1 if z == "p" else -1 for z in signs]
    assert enclose(D, interval).sign() == -s
    sample = []
    for (a, b), mass in zip(GROUPS, w):
        d = 1+interval*Fraction(a, 1000)
        observation = 11*d*enclose(mass, interval)/(2 if b else 1)
        assert d.sign() == observation.sign() == 1
        for y in ([b, -b] if b else [0]):
            sample.append((a, y, d, observation))
    return interval, sample


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    keys = ("pp", "pn", "np", "nn")
    parser.add_argument("signs", choices=keys, nargs="?")
    parser.add_argument("coefficient", nargs="?")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    if bool(args.signs) != bool(args.coefficient):
        parser.error("supply both signs and the positive fifth coefficient")
    data = verify()
    if args.signs is None:
        for pair in keys:
            for value in ("1/100", "1", "100"):
                inverse(pair, value, data)
        print("12 inverse brackets and 132 positive observed coordinates certified.")
    else:
        center, rows = inverse(args.signs, args.coefficient, data)
        print("u in", display(center, 26))
        print("1000 times slopes | center variance | observed variance")
        for x, y, d, observed in rows:
            print(f"({x}, {y}) | {display(d)} | {display(observed)}")
