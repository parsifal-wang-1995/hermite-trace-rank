"""Certify rational covariance models at algebraic centers by a box contraction.

Use --samples to print certified intervals for the center and observed
diagonal entries. A7 and A9 signs give the transverse and residual signs in order.
The displayed seeds need no accuracy guarantee. A few rational Newton updates
choose the center of a box. Every final assertion uses outward integer interval
bounds, including the derivative of the equations and the unfolding test.
"""
from argparse import ArgumentParser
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


SHAPE7 = [(-6, 2), (1, 1), (-5, -7), (8, 2), (1, 8), (-8, -3), (1, 6)]
SEEDS7 = {
    "E7": ("-0.25976629874962776", "-0.04624232438499786", "-0.5267963715033004", "0.36152429867655816"),
    "D7-": ("-0.17264127010465868", "-0.1690441107967524", "-0.24783785634149255", "0.4575597429021065"),
    "D7+": ("-0.11494734783759399", "-0.5599604488521661", "-0.9058947200421343", "1.1824861426200803"),
    "A7--": ("-0.1689380603251547", "-0.17138909595552065", "-0.26510155096038995", "0.4583641423905252", "-0.0002364664143397129"),
    "A7+-": ("0.2490535629963956", "-0.23559707992465864", "-0.7994180846496248", "0.6131193676203875", "0.23712335182801797"),
    "A7-+": ("-0.20265957105892324", "-0.5355582354500475", "-0.34434593826777465", "1.2427791974780427", "-0.044722062810010454"),
    "A7++": ("0.36947909356421554", "-0.42301272533856155", "-0.11286368025715222", "0.5367025106871551", "0.34946597525111067"),
}

SHAPE8 = [(-1, -1), (7, 3), (6, -7), (1, 6), (-7, -5), (8, -2), (3, 6), (3, -4)]
SEEDS8 = {
    "E8": ("0.40177376486327065", "-0.03340208283761449", "-1.2020734704580636", "0.026835673048283583", "0.24407824359083535"),
    "D8-": ("0.22417324065586167", "0.16272402710807712", "-0.6871920963020568", "0.02479578515685499", "0.3809124397710712"),
    "D8+": ("0.3595955733081922", "0.051695238172332486", "-0.838181594460094", "0.031167902712378084", "0.29320020222473936"),
    "A8-": ("0.3168599415851334", "0.4509426351146204", "-0.4551053648445319", "-0.04683629037838169", "0.6496014025659389", "-2.841590546180345e-05"),
    "A8+": ("0.07565618082342246", "0.14634720011774302", "-0.19217380678497326", "0.05668139136286081", "0.23839491559735865", "0.10836647348152871"),
}


SHAPE9 = [(827, 0), (-346, 0), (-526, 747), (-526, -747), (310, 249), (310, -249), (302, 0), (-214, 299), (-214, -299)]
SEEDS9 = {
    "E8-nine": ("-0.2501860196467663", "-0.47538132682797013", "-1.4679155360915492", "0.8490416470646381", "0.6179929016911505", "0.08"),
    "D9-": ("-0.3035797887134821", "-0.3356286661515364", "0.21608711212368756", "0.570705191700588", "0.3590047820733003", "0.1964413349054862"),
    "D9+": ("-0.20506901218425766", "0.2895487644782045", "0.12149900420426474", "0.49450414967052264", "0.2693619975485948", "0.4168680229460386"),
    "A9--": ("-0.3014567676034255", "-0.33878996151282365", "0.2257963426572525", "0.5688273145641238", "0.3615038900848181", "0.19681474737715374", "-1.442898922885081e-05"),
    "A9+-": ("0.09770397492151273", "-0.3717747625751085", "0.8271977853337587", "0.3070189839193049", "0.5591177812614159", "0.22652947438673993", "0.0007183991396218886"),
    "A9-+": ("0.005388672021404233", "-0.06922337249796091", "0.5110857774714298", "0.40937270451996904", "0.41239266393462065", "0.350500252331901", "-0.0016236410521689288"),
    "A9++": ("-0.45832814926275256", "0.28648724168036055", "0.237675287301228", "0.728537780774438", "0.1836988014122272", "0.31691122614762113", "0.012314361907911688"),
}



SHAPE10 = [
    (1000, 0), (-1000, 0), (13, 410), (13, -410), (-936, 1000), (-936, -1000),
    (-289, 0), (629, 0), (-783, 545), (-783, -545),
]
SEEDS10 = {
    "A10-ten-": (
        "-0.23177662886730532", "0.040868117701906445", "-0.588717400167485", "0.5228095983783642",
        "0.2891954925303781", "0.13624909320726575", "0.10797798082272982", "-0.013142829422347343",
    ),
    "A10-ten+": (
        "-0.47994273888315064", "-0.2182805005014386", "-0.3163828193231386", "0.48303601822503306",
        "0.4937900622255113", "0.08342028457263315", "0.03530621814812333", "0.00157877566464",
    ),
    "D10-ten-": (
        "-0.10713612970992131", "-0.182249829662051", "-0.9023437882062062", "0.6476437419044451",
        "0.19303608210910744", "0.2536475671757713", "0.0794504970332183",
    ),
    "D10-ten+": (
        "-0.41081013069443245", "0.17309228869603835", "0.30503808474358657", "0.48390759831885966",
        "0.40534096313030543", "0.05047985388734584", "0.0898323719044873",
    ),
}

# The eleven-entry model has one redundant free weight. Fix it in the
# equations below, keeping all eleven sample directions in the rank tests.
SHAPE11 = [(-892, 0), (-42, 0), (-1000, 965), (-1000, -965), (1000, 1000), (1000, -1000), (764, 0), (-620, 566), (-620, -566), (469, 784), (469, -784)]
SEEDS11 = {
    "A10-": (
        "0.16096119976293122", "-0.2011131189334532", "0.16268306301485616", "0.07917134502661595",
        "0.3789305225161879", "0.18792876082282026", "0.18897302029803315", "0.02", "-0.012059104229653913",
    ),
    "A10+": (
        "0.24195847906442192", "-0.10389111732802851", "0.15193453752270875", "0.08225545442394772",
        "0.36294541272343883", "0.24946167734881267", "0.10773045372311658", "0.02", "0.03581375599796125",
    ),
    "D10-": (
        "0.13398035202429956", "-0.2505891064097174", "0.092479991078553", "0.09551089225847559",
        "0.4043725730898367", "0.17357597859311621", "0.2212891587531941", "0",
    ),
    "D10+": (
        "-0.1214974437358867", "0.047879149485867814", "0.41481529917802035", "0.08753799964142805",
        "0.04076747188584437", "0.14714690232274513", "0.1905996458344659", "0",
    ),
}

RADIUS = Q(1, 10**36)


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
    if case in SEEDS10:
        return [(Q(a, 1000), Q(b, 1000)) for a, b in SHAPE10], list(map(Q, SEEDS10[case]))
    if case in SEEDS11:
        return [(Q(a, 1000), Q(b, 1000)) for a, b in SHAPE11], list(map(Q, SEEDS11[case]))
    if case in SEEDS9:
        return [(Q(a, 1000), Q(b, 1000)) for a, b in SHAPE9], list(map(Q, SEEDS9[case]))
    if case in SEEDS7 or case in SEEDS8:
        shape, seeds = (SHAPE7, SEEDS7) if case in SEEDS7 else (SHAPE8, SEEDS8)
        return [(Q(a, 8), Q(b, 8)) for a, b in shape], list(map(Q, seeds[case]))
    if case not in ("E7-near", "E8-near"):
        raise ValueError(case)
    data = algebraic_nodes(case[:2])
    def rounded(v):
        return Q(int(floor(v*10**18)), 10**18)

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
            assert len(coords) == 4+len(free)
            direction = veronese(v*slope-u, 1, -slope)
            rhs = [a+coords[-1]*b for a, b in zip(rhs, direction)]
        signed = [None]*n
        for i, coefficient in zip(free, coords[3:3+len(free)]):
            signed[i] = coefficient*den[i]**2
            rhs = [p-coefficient*f for p, f in zip(rhs, vectors[i])]
        for i, row in zip(fixed, inv):
            signed[i] = dot(row, rhs)*den[i]**2
        xs = [a-h for a in aa]
        ys = [b-k+slope*a for a, b in zip(xs, bb)]
        return xs, ys, signed
    return centered


def expansion(data, degree):
    """A bivariate profile jet, usable with interval or dual coefficients."""
    xs, ys, signed = data
    n = len(xs)
    uniform = [Q(1, n)]*n
    mass = [(Q(1, n)+e)/2 for e in signed]
    S, jet = {}, {}
    for k in range(2, degree+1):
        for i in range(k+1):
            j = k-i
            values = [comb(k, i)*x**i*y**j for x, y in zip(xs, ys)]
            S[i, j] = (-1)**k*dot(mass, values)
            jet[i, j] = S[i, j]+Q((-1)**(k+1), k)*dot(uniform, values)

    def multiply(a, b):
        result = {}
        for (i, j), c in a.items():
            for (r, s), e in b.items():
                if i+j+r+s <= degree:
                    key = i+r, j+s
                    result[key] = result.get(key, 0)+c*e
        return result

    power = S
    for k in range(2, degree//2+1):
        power = multiply(power, S)
        for key, c in power.items():
            jet[key] += (-1)**(k+1)*c/k
    return jet


def univariate_coefficients(data, rho, n):
    """Eliminate the transverse variable from an A_n chart, through degree n+1."""
    jet = expansion(data, n+1)
    # Impose the identities supplied by the center chart.
    jet[2, 0], jet[1, 1], jet[0, 2] = rho/2, rho.constant(0), rho.constant(0)
    gradient = {(i-1, j): i*c for (i, j), c in jet.items() if i}
    curve = {}
    for k in range(2, n):
        curve[k] = -compose(gradient, curve, k)/rho
    return [compose(jet, curve, j) for j in range(3, n+2)], curve


def double_direction(data, n):
    """The second branch of the x-derivative equation at a double tangent."""
    jet = expansion(data, n-1)
    eq = [jet[0, 3], jet[1, 2]]
    b = jet[2, 1]
    for key in [(2, 0), (1, 1), (0, 2), (0, 3), (1, 2)]:
        jet[key] = b.constant(0)
    grad = {(i-1, j): i*c for (i, j), c in jet.items() if i}
    curve = {}
    for k in range(2, n-2):
        # The term 2b*x*y contributes to degree k+1.
        curve[k] = -compose(grad, curve, k+1)/(2*b)
    eq += [compose(jet, curve, j) for j in range(4, n-1)]
    return eq, [b, compose(jet, curve, n-1) * b**(n-1)]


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


def invariants(case, data, length):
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
        return double_direction(data, length)
    if case.startswith("E6"):
        return cubic[1:], [cubic[0], q4]
    if case.startswith("E7"):
        return [*cubic[1:], q4], [cubic[0], mixed]
    return [*cubic[1:], q4, mixed], [cubic[0], q5]


def certificate(case, shape, seed):
    n = len(seed)
    center = chart(shape)
    length = 10 if case in SEEDS11 else len(shape)

    def system(p, radius=Q(0)):
        data = center([Dual(Box.bound(z-radius, z+radius), [int(i == j) for j in range(n)])
                       for i, z in enumerate(p)])
        if case.startswith("A"):
            rho = Dual(Box.bound(p[-1]-radius, p[-1]+radius), [0]*(n-1)+[1])
            terms, _ = univariate_coefficients(data, rho, length)
            equations, signs = terms[:-1], [terms[-1], rho]
        else:
            equations, signs = invariants(case, data, length)
            if case == "E8-nine":
                # Only eight columns are needed here. Fix the final free coefficient.
                equations.append(Dual(Box.bound(p[-1]-radius, p[-1]+radius),
                                      [0]*(n-1)+[1])-Q(2, 25))
        if case in SEEDS11:
            fixed = Q(1, 50) if case.startswith("A") else Q(0)
            equations.append(Dual(Box.bound(p[7]-radius, p[7]+radius),
                                  [int(i == 7) for i in range(n)])-fixed)
        assert len(equations) == n
        return [e.value for e in equations], [e.gradient for e in equations], signs, data

    # Choose a box with rational arithmetic. No convergence assumption is needed.
    point = seed
    for _ in range(7):
        values, jac, _, _ = system(point)
        inverse_jac = inverse([[middle(z) for z in row] for row in jac])
        point = [round_to(u-dot(row, list(map(middle, values))), 77)
                 for u, row in zip(point, inverse_jac)]
    radius = RADIUS
    values, jac, _, _ = system(point)
    inv = inverse([[middle(z) for z in row] for row in jac])
    _, deriv, signs, data = system(point, radius)
    error = max(absolute(dot(row, values)) for row in inv)
    contraction = max(sum(absolute(a-int(i == j)) for j, a in enumerate(row))
                      for i, row in enumerate(matmul(inv, deriv)))
    assert error+radius*contraction < radius
    if case in SEEDS9:
        assert contraction < Q(1, 10**20) and error < Q(1, 10**66)
    else:
        assert contraction < Q(1, 10**22) and error < Q(1, 10**70)
    if case in START or case.endswith("-near"):
        assert contraction < Q(1, 10**26) and error < Q(1, 10**61)
        assert all((l.value+Q(1, len(shape))-Q(1, 100)).sign() > 0 for l in data[-1])
    assert all((l.value+Q(1, len(shape))).sign() > 0 for l in data[-1])
    leading, final = [a.value.sign() for a in signs]
    if case.startswith(("A7", "A9")):
        assert final == (1 if case[2] == "+" else -1)
        assert leading == (1 if case[3] == "+" else -1)
    elif case.endswith(("+", "-")):
        assert final == (1 if case.endswith("+") else -1)
    else:
        assert leading and final
    if case.startswith("A"):
        _, curve = univariate_coefficients(data, signs[-1], length)
        mat = []
        for a, b in zip(data[0], data[1]):
            reciprocal = [Box.bound(1)]
            for j in range(1, length):
                reciprocal.append(-b.value*reciprocal[j-1]-sum(
                    a.value*curve[k].value*reciprocal[j-k] for k in range(2, j+1)))
            mat.append(reciprocal)
        full_rank([list(row) for row in zip(*mat)])
    else:
        check_unfolding([[v.value for v in row] for row in data], length-2 if case.startswith("D") else 4)
    return point, contraction, error


def check_unfolding(data, degree):
    """An interval minor modulo the indicated total degree cutoff."""
    x, y, lam = data
    exps = [(j-i, i) for j in range(degree+1) for i in range(j+1)]
    jet = expansion(data, degree+1)
    for idx in [(0, 2), (1, 1), (2, 0)]:
        del jet[idx]

    columns = []
    for dx, dy in [(1, 0), (0, 1)]:
        for r, s in exps:
            if r+s > degree-2:
                continue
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


def decimal_box(z, digits=18):
    """Outward decimal enclosure, rounded from the integer interval."""
    scale = 10**digits
    lo, hi = z.lo*scale//Box.unit, -(-z.hi*scale//Box.unit)
    def show(a):
        sign = "-" if a < 0 else ""
        a = abs(a)
        return f"{sign}{a//scale}.{a%scale:0{digits}d}"
    return f"[{show(lo)}, {show(hi)}]"


def display_samples(shape, point):
    coords = [Dual(Box.bound(z-RADIUS, z+RADIUS), []) for z in point]
    signed = chart(shape)(coords)[2]
    u, v = coords[0].value, coords[1].value
    print("  row | slopes | center variance | observed variance")
    for i, ((a, b), coefficient) in enumerate(zip(shape, signed), 1):
        den = 1+a*u+b*v
        sample = den*(1+len(shape)*coefficient.value)/2
        assert den.sign() == sample.sign() == 1
        print(f"  {i} | ({a}, {b}) | {decimal_box(den)} | {decimal_box(sample)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--samples", action="store_true")
    parser.add_argument("cases", nargs="*", help="e.g. D6+ A7-- E8")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    for case in args.cases or [*START, "E7-near", "E8-near", *SEEDS7, *SEEDS8, *SEEDS9, *SEEDS11, *SEEDS10]:
        model, initial = rational_data(case)
        point, norm, error = certificate(case, model, initial)
        print(case, "certified positive center, contraction and full unfolding rank",
              "at", *(str(float(x)) for x in point[:2]))
        if args.samples:
            display_samples(model, point)
