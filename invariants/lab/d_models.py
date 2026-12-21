"""One rational linear covariance model for both real D_n germs, n >= 7.

Search uses mpmath. Acceptance uses only integer interval arithmetic on
the rational slopes and two disjoint rational intervals for the center.
No property of the floating point candidates is assumed by certify().
Run without arguments for n=7,...,16 or list the desired n on the command
line. The existence proof for arbitrary n is independent of search.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import prod

from mpmath import mp
from pencil_solver import locations, direction_data


class Box:
    """An interval [lo,hi]/unit, rounded outward after products and quotients."""
    unit = 10**100

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @classmethod
    def bound(cls, a, b=None):
        if isinstance(a, cls):
            return a
        a = Q(a)*cls.unit
        b = a if b is None else Q(b)*cls.unit
        return cls(a.numerator//a.denominator, -(-b.numerator//b.denominator))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        b = self.bound(other)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-self.bound(other))

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        b = self.bound(other)
        edges = self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi
        return Box(min(edges)//self.unit, -(-max(edges)//self.unit))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = self.bound(other)
        if b.lo*b.hi <= 0:
            raise ArithmeticError("division across zero")
        # Reciprocal is decreasing on each side of zero.
        return self*Box(self.unit**2//b.hi, -(-self.unit**2//b.lo))

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        z = Box.bound(1)
        for _ in range(exponent):
            z = z*self
        return z

    def sign(self):
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        raise ArithmeticError("undetermined sign")


def exact_chart(slopes, center):
    d, n = len(slopes), len(slopes)+2
    k = d//2
    x = []
    for a in slopes:
        den = 1+center*a
        if den.sign() != 1:
            raise ArithmeticError("outside the positive model")
        x.append(Box.bound(a)/den)
    # Multiply the generalized binomials independently of the search recurrence.
    coeffs = [Box.bound(1)]+[Box.bound(0) for _ in range(d+1)]
    for i, node in enumerate(x):
        alpha = 1-Q(3 if i == k else 1, n)
        terms = [Box.bound(1)]
        for j in range(1, d+2):
            terms.append(terms[-1]*node*(alpha-j+1)/j)
        coeffs = [sum(coeffs[h]*terms[j-h] for h in range(j+1))
                  for j in range(d+2)]
    return x, coeffs


def certify(slopes, brackets):
    """Certify opposite signs and admissible positive masses at the two roots."""
    assert len(set(slopes)) == len(slopes) and len(slopes) >= 5
    assert all(isinstance(z, Q) for z in slopes)
    assert len(brackets) == 2 and brackets[0][1] < brackets[1][0]
    d, n = len(slopes), len(slopes)+2
    k = d//2
    signs = []
    for a, b in brackets:
        assert isinstance(a, Q) and isinstance(b, Q) and a < b
        left = exact_chart(slopes, Box.bound(a))[1][d]
        right = exact_chart(slopes, Box.bound(b))[1][d]
        if left.sign() == right.sign():
            raise ArithmeticError("no certified crossing")
        x, coeffs = exact_chart(slopes, Box.bound(a, b))
        for i, node in enumerate(x):
            value = sum(c*(-1)**j*node**(d-1-j) for j, c in enumerate(coeffs[:d]))
            denominator = prod(node-y for j, y in enumerate(x) if j != i)
            mass = value/denominator
            line_weight = mass-(Q(1, n) if i == k else 0)
            if line_weight.sign() != 1:
                raise ArithmeticError("nonpositive line mass")
        mixed = (sum(x)+2*x[k])/n-x[k]
        # The axis coefficient has sign -C_(d+1) and the mixed term
        # has sign mean - x[k]. Reflect the axis when the latter is negative.
        signs.append(-coeffs[d+1].sign()*mixed.sign()**(d+1))
    if signs[0] == signs[1]:
        raise ArithmeticError("the two real forms must differ")
    return signs


def numerical_coefficients(slopes, u=0):
    n, k = len(slopes)+2, len(slopes)//2
    nodes = [a/(1+a*u) for a in slopes]
    alpha = [1-mp.mpf(3 if i == k else 1)/n for i in range(len(nodes))]
    power = [mp.fsum(w*z**j for w, z in zip(alpha, nodes)) for j in range(1, n+1)]
    coeffs = [mp.one]
    for j in range(1, n+1):
        coeffs.append(mp.fsum((-1)**i*power[i]*coeffs[j-1-i] for i in range(j))/j)
    return coeffs


def candidates(n):
    """Generate candidates near the central pencil of the existence proof."""
    d = n-2
    m = d if d % 2 else d-1
    k = d//2
    groups = [1]*m
    groups[m//2] = n-m+1
    initial, _ = direction_data(locations([mp.zero]*(2*m-3), groups))
    for small in ("0.0005", "0.025", "0.00002", "0.000001", "0.00000005"):
        eps = mp.mpf(small)
        slopes = initial[:]
        slopes[m//2] = eps
        if d != m:
            slopes.insert(m//2, -eps)

        def match(a, b):
            return numerical_coefficients([a, *slopes[1:-1], b])[d:d+2]

        try:
            slopes[0], slopes[-1] = mp.findroot(match, (slopes[0], slopes[-1]))
        except (ValueError, ZeroDivisionError):
            continue
        c = numerical_coefficients(slopes)
        partial = (1-mp.one/n)*mp.fsum(c[d-1-i]*(-slopes[0])**i for i in range(d))
        if not partial or not c[d+2]:
            continue
        for digits in (3, 5, 7, 9):
            jump = mp.mpf(10)**(-digits)
            adjusted = slopes[:]
            adjusted[0] -= (d+2)*(d+1)*jump**2*c[d+2]/(2*partial)
            scale = 10**(2*digits+6)
            poles = [Q(int(mp.nint(z*scale)), scale) for z in adjusted]
            rounded = [mp.mpf(z.numerator)/z.denominator for z in poles]
            try:
                roots = [mp.findroot(lambda h: numerical_coefficients(rounded, h)[d],
                                     (j*jump/2, 2*j*jump)) for j in (-1, 1)]
            except (ValueError, ZeroDivisionError):
                continue
            # Rational boxes need no assumption on the accuracy of these roots.
            centers = sorted(int(mp.nint(z*10**38)) for z in roots)
            if centers[1]-centers[0] > 4:
                yield poles, [(Q(z-2, 10**38), Q(z+2, 10**38)) for z in centers]


def construct(n):
    if n < 7:
        raise ValueError("Use minimal_models.py for n below seven.")
    with mp.workdps(max(90, 5*n)):
        for poles, brackets in candidates(n):
            try:
                signs = certify(poles, brackets)
                return poles, brackets, signs
            except ArithmeticError:
                continue
    raise ArithmeticError("No certified candidate at this search precision.")


def seven():
    """The exact example on page 80. No search involved."""
    slopes = [Q(a, 10**12) for a in
              (-1000949449239, -586626929364, 500000000, 586626929364, 999043587998)]
    boxes = [(Q(a, 10**7), Q(b, 10**7)) for a, b in [(-11640, -11638), (9117, 9119)]]
    assert certify(slopes, boxes) == [-1, 1]


if __name__ == "__main__":
    seven()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int)
    args = parser.parse_args()
    for n in args.sizes or range(7, 17):
        poles, brackets, signs = construct(n)
        print(f"n={n} certified signs {signs}.")
        if args.sizes:
            print("Line slopes:", *poles)
            print("Off-axis slopes:", (poles[len(poles)//2], "+/-1"))
            for interval, sign in zip(brackets, signs):
                print(f"D_{n} sign {sign:+d}, central parameter in", *interval)
