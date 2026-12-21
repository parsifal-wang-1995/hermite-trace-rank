"""Certify rational covariance models at algebraic centers by a box contraction.

The displayed seeds need no accuracy guarantee. A few rational Newton updates
choose the center of a box. Every final assertion uses outward integer interval
bounds, including the derivative of the equations and the unfolding test.
"""
from fractions import Fraction as Q
from math import comb

from sympy import Matrix, floor

from d_models import Box
from exceptional_models import nodes as algebraic_nodes

SIX = [(0, 2), (7, 2), (6, 4), (-1, -2), (-5, 4), (0, -7)]
START = {
    "A6+": ("0.08730411133714808", "-0.0515269344801866", "0.7476473539009938", "1.6995832493467613"),
    "A6-": ("0.09619726513473452", "-0.03185897568612996", "0.8235959877451223", "-0.08457928594897432"),
    "E6+": ("0.1491351829532203", "0.0369089918425645", "0.8548533331012219"),
    "E6-": ("0.1028155033179958", "-0.0230638514381156", "0.7866998131516756"),
    "D6+": ("0.0808351308455724", "-0.0558544985370405", "0.594698253969072"),
    "D6-": ("0.0951860923227731", "-0.0336733040345854", "0.8695378090189511"),
}


class Dual:
    """An interval value with all first derivatives in independent parameters."""
    def __init__(self, value, gradient):
        self.value = Box.bound(value)
        self.gradient = [Box.bound(v) for v in gradient]

    def constant(self, c):
        if isinstance(c, Dual):
            return c
        return Dual(c, [0]*len(self.gradient))

    def __neg__(self):
        return Dual(-self.value, [-a for a in self.gradient])

    def __add__(self, other):
        b = self.constant(other)
        return Dual(self.value+b.value, [x+y for x, y in zip(self.gradient, b.gradient)])

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        b = self.constant(other)
        return Dual(self.value*b.value, [x*b.value+y*self.value
                                         for x, y in zip(self.gradient, b.gradient)])

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = self.constant(other)
        t = self.value/b.value
        return Dual(t, [(x-t*y)/b.value for x, y in zip(self.gradient, b.gradient)])

    def __rtruediv__(self, other):
        return self.constant(other)/self

    def __pow__(self, exponent):
        if not exponent:
            return self.constant(1)
        assert exponent >= 1
        factor = exponent*self.value**(exponent-1)
        return Dual(self.value**exponent, [factor*x for x in self.gradient])


def veronese(a, b, c):
    return [a*a, a*b, a*c, b*b, b*c, c*c]


def dot(row, col):
    return sum(a*b for a, b in zip(row, col))


def matmul(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def inverse(a):
    return [[Q(z) for z in row] for row in Matrix(a).inv().tolist()]


def middle(u):
    return Q(u.lo+u.hi, 2*Box.unit)


def absolute(u):
    return Q(max(abs(u.lo), abs(u.hi)), Box.unit)


def round_to(z, digits):
    scale = 10**digits
    return Q(round(Q(z)*scale), scale)


def rational_data(case):
    if case in START:
        return [(Q(a), Q(b)) for a, b in SIX], list(map(Q, START[case]))
    if case not in ("E7", "E8"):
        raise ValueError(case)
    data = algebraic_nodes(case)
    rounded = lambda v: Q(int(floor(v*10**18)), 10**18)
    shape = [(rounded(a), rounded(b)) for a, b, _ in data]
    return shape, [Q(0), Q(0), Q(0)]+[rounded(data[i][2]) for i in free_indices(shape)]


def free_indices(shape):
    pivots = Matrix([veronese(1, a, b) for a, b in shape]).T.rref()[1]
    assert len(pivots) == 6
    return [i for i in range(len(shape)) if i not in pivots]


def chart(shape):
    """Choose the six pivot columns of the quadratic evaluation matrix."""
    n = len(shape)
    free = free_indices(shape)
    fixed = [i for i in range(n) if i not in free]
    vectors = [veronese(1, a, b) for a, b in shape]
    inv = inverse(list(zip(*(vectors[i] for i in fixed))))

    def centered(coords):
        u, v, slope = coords[:3]
        den = [1+a*u+b*v for a, b in shape]
        if any(d.value.sign() < 0 for d in den):
            raise ArithmeticError("center outside the model")
        aa = [a/d for (a, _), d in zip(shape, den)]
        bb = [b/d for (_, b), d in zip(shape, den)]
        h, k = sum(aa)/n, sum(bb)/n
        mean = [sum(1/d for d in den)/n, h, k]
        rhs = veronese(*mean)
        if len(coords) > 3+len(free):
            # The extra parameter prescribes the sole nonzero Hessian entry.
            assert not free and len(coords) == 4
            direction = veronese(v*slope-u, 1, -slope)
            rhs = [a+coords[-1]*b for a, b in zip(rhs, direction)]
        signed = [None]*n
        for i, coefficient in zip(free, coords[3:]):
            signed[i] = coefficient*den[i]**2
            rhs = [p-coefficient*f for p, f in zip(rhs, vectors[i])]
        for i, row in zip(fixed, inv):
            signed[i] = dot(row, rhs)*den[i]**2
        xs = [a-h for a in aa]
        ys = [b-k+slope*a for a, b in zip(xs, bb)]
        return xs, ys, signed
    return centered


def univariate_coefficients(data, rho):
    """Eliminate the transverse variable from the A6 chart, through degree 7."""
    xs, ys, signed = data
    n = len(xs)
    uniform = [Q(1, n)]*n
    mass = [(Q(1, n)+l)/2 for l in signed]
    S, jet = {}, {}
    for k in range(2, 8):
        for i in range(k+1):
            j = k-i
            values = [comb(k, i)*x**i*y**j for x, y in zip(xs, ys)]
            S[i, j] = (-1)**k*dot(mass, values)
            jet[i, j] = S[i, j]+Q((-1)**(k+1), k)*dot(uniform, values)

    def multiply(a, b):
        result = {}
        for (i, j), c in a.items():
            for (r, s), e in b.items():
                if i+j+r+s <= 7:
                    key = i+r, j+s
                    result[key] = result.get(key, 0)+c*e
        return result

    square = multiply(S, S)
    for key, c in square.items():
        jet[key] -= c/2
    for key, c in multiply(square, S).items():
        jet[key] += c/3
    # The chart imposes the Hessian symbolically. Use those identities to
    # prevent cancellation in the interval evaluation of low coefficients.
    jet[2, 0], jet[1, 1], jet[0, 2] = rho/2, rho.constant(0), rho.constant(0)
    gradient = {(i-1, j): i*c for (i, j), c in jet.items() if i}
    # Solve dF/dx=0 modulo y^6. Its linear coefficient in x is rho.
    curve = {}
    for k in range(2, 6):
        curve[k] = -compose(gradient, curve, k)/rho
    return [compose(jet, curve, j) for j in range(3, 8)], curve


def compose(poly, curve, degree):
    """Coefficient of y^degree in poly(curve(y), y)."""
    power = {0: 1}
    ans = 0
    for i in range(degree//2+1):
        for j, c in power.items():
            if (i, degree-j) in poly:
                ans += c*poly[i, degree-j]
        nxt = {}
        for j, c in power.items():
            for k, a in curve.items():
                if j+k <= degree:
                    nxt[j+k] = nxt.get(j+k, 0)+c*a
        power = nxt
    return ans


def invariants(case, data):
    x, y, lam = data
    n = len(x)
    def moment(i, j, multiplier):
        return sum((Q(1, n)+multiplier*l)*a**i*b**j for l, a, b in zip(lam, x, y))
    cubic = [-Q(comb(3, j), 6)*moment(3-j, j, 3) for j in range(4)]
    yy = moment(0, 2, 0)
    xy = moment(1, 1, 0)
    q4 = moment(0, 4, 2)/4-yy**2/8
    mixed = moment(1, 3, 2)-xy*yy/2
    q5 = -3*moment(0, 5, Q(5, 3))/10+yy*moment(0, 3, 0)/6
    if case.startswith("D"):
        return [*cubic[2:], q4], [cubic[1], cubic[1]*q5-mixed**2/4]
    if case.startswith("E6"):
        return cubic[1:], [cubic[0], q4]
    if case == "E7":
        return [*cubic[1:], q4], [cubic[0], mixed]
    return [*cubic[1:], q4, mixed], [cubic[0], q5]


def certificate(case, shape, seed):
    n = len(seed)
    center = chart(shape)

    def system(p, radius=Q(0)):
        data = center([Dual(Box.bound(z-radius, z+radius), [int(i == j) for j in range(n)])
                       for i, z in enumerate(p)])
        if case.startswith("A"):
            rho = Dual(Box.bound(p[-1]-radius, p[-1]+radius), [0, 0, 0, 1])
            terms, _ = univariate_coefficients(data, rho)
            equations, signs = terms[:4], [terms[4], rho]
        else:
            equations, signs = invariants(case, data)
        assert len(equations) == n
        return [e.value for e in equations], [e.gradient for e in equations], signs, data

    # Choose a box with rational arithmetic. No convergence assumption is needed.
    point = seed
    for _ in range(4):
        values, jac, _, _ = system(point)
        inverse_jac = inverse([[middle(z) for z in row] for row in jac])
        point = [round_to(u-dot(row, list(map(middle, values))), 62)
                 for u, row in zip(point, inverse_jac)]
    radius = Q(1, 10**36)
    values, jac, _, _ = system(point)
    inv = inverse([[middle(z) for z in row] for row in jac])
    _, deriv, signs, data = system(point, radius)
    error = max(absolute(dot(row, values)) for row in inv)
    contraction = max(sum(absolute(a-int(i == j)) for j, a in enumerate(row))
                      for i, row in enumerate(matmul(inv, deriv)))
    assert error+radius*contraction < radius
    assert contraction < Q(1, 10**26) and error < Q(1, 10**61)
    assert all((l.value+Q(1, len(shape))-Q(1, 100)).sign() > 0 for l in data[-1])
    leading, final = [a.value.sign() for a in signs]
    if case.endswith(("+", "-")):
        assert final == (1 if case.endswith("+") else -1)
    else:
        assert leading and final
    if case.startswith("A"):
        _, curve = univariate_coefficients(data, signs[-1])
        mat = []
        for a, b in zip(data[0], data[1]):
            reciprocal = [Box.bound(1)]
            for j in range(1, 6):
                reciprocal.append(-b.value*reciprocal[j-1]-sum(
                    a.value*curve[k].value*reciprocal[j-k] for k in range(2, j+1)))
            mat.append(reciprocal)
        full_rank(mat)
    else:
        check_unfolding([[v.value for v in row] for row in data])
    return point, contraction, error


def check_unfolding(data):
    """Compute an interval minor modulo the fifth power of the maximal ideal."""
    x, y, lam = data
    n = len(x)
    exps = [(j-i, i) for j in range(5) for i in range(j+1)]
    def moment(i, j, w):
        return sum(c*a**i*b**j for c, a, b in zip(w, x, y))*comb(i+j, i)
    sample = [(l+Q(1, n))/2 for l in lam]
    mu = {(i, j): moment(i, j, [Q(1, n)]*n)
          for d in range(2, 6) for i, j in [(d-j, j) for j in range(d+1)]}
    mass = {(i, j): moment(i, j, sample) for i, j in mu}
    jet = {}
    for i, j in mu:
        d = i+j
        if d < 3:
            continue
        value = (-1)**d*(mass[i, j]-mu[i, j]/d)
        if d in (4, 5):
            convolution = sum(mass[a, 2-a]*mass[i-a, j-2+a] for a in range(3)
                              if i >= a and j >= 2-a)
            value += (-convolution/2 if d == 4 else convolution)
        jet[i, j] = value

    columns = []
    for dx, dy in [(1, 0), (0, 1)]:
        for r, s in exps[:6]:
            col = {}
            for (i, j), c in jet.items():
                if i >= dx and j >= dy:
                    col[i+r-dx, j+s-dy] = (i*dx+j*dy)*c
            columns.append([col.get(pair, Box.bound(0)) for pair in exps])
    for a, b in zip(x, y):
        columns.append([(-1)**(i+j)*comb(i+j, i)*a**i*b**j for i, j in exps])
    # Each accepted pivot is bounded away from zero throughout the box.
    full_rank([list(r) for r in zip(*columns)])


def full_rank(mat):
    count = len(mat)
    rank = 0
    for j in range(len(mat[0])):
        pivots = [i for i in range(rank, count) if mat[i][j].lo*mat[i][j].hi > 0]
        if not pivots:
            continue
        p = max(pivots, key=lambda i: absolute(mat[i][j]))
        mat[rank], mat[p] = mat[p], mat[rank]
        for i in range(rank+1, count):
            ratio = mat[i][j]/mat[rank][j]
            for k in range(j+1, len(mat[0])):
                mat[i][k] -= ratio*mat[rank][k]
        rank += 1
    assert rank == count, rank


if __name__ == "__main__":
    for case in [*START, "E7", "E8"]:
        point, norm, error = certificate(case, *rational_data(case))
        print(case, "certified positive center, contraction and full unfolding rank",
              "at", *(str(float(x)) for x in point[:2]))
