"""Two nine-point quartics with identical rational critical heights.

Each center is certified by a contraction in 27 variables. The leading
quartics, Hessian signatures and all affine triples are checked by integer
interval arithmetic. The signs in the program use F and -G before the
simultaneous sign reversal used in the product application.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from mpmath import mp

from d_models import Box
from exceptional_centers import Dual, absolute, dot, matmul, middle, round_to

C, B = Q("1.032622535"), Q("1.874808635")
HEIGHTS = list(map(Q, ["-100000000000", "-0.424", "-0.4234", "-0.4144",
                        "-0.0001", "0.0002", "0.41435", "0.4235", "0.4241"]))
SEEDS = {
    1: """
        0.00010620684539298676624783413 0.073080900667852489671049236 -0.41368117572535625810383302
        -1.99958124148058644223645 -0.72812850788436268615926383 -0.20018186369940367020295433
        -0.00091884068634618397841580729 0.00021849935526709728988898134 0.00094838710576971497221377524
        -7290.851413952183730209422058 -0.000229777243314398467556347785
        0.0001333890273309233791985919269 -0.3176255673350785172771710394
        -0.0002652397662977209544676996509 0.3150267602463314091408308526
        -0.01981363587068224124113177203 0.002529650313499428285835208464
        -0.7715530595512455855758459926 -0.6437825225652260931406063112
        -0.7712456835346859754373728938 0.6433604293863582251109705612
        -1.190769752898170195743992605 -0.0001417275078886975765835214404
        1.000312112004240605145569243 -1.210262268960458877427487032
        0.9998272406849079511527069714 1.209746327508242581758775204
    """,
    -1: """
        -0.00010627740801345866510991615 0.072716230929284765096839658 -0.41363836405803658943954188
        -1.9981879822356444610466457 -0.72780478008607551080804234 -0.20160312104325542694731694
        0.00091348170847173896268550032 -0.00021783714377801859557090743 -0.00094450715279491023151852375
        7288.430640752151089099631546 0.0002285586147051447971897414344
        1.000399472622890216389460149 -1.210243949309671882260299506
        1.000881842946838844009459858 1.210757120132729228878527456
        -1.190474794964435911658834979 0.0001406134897678306476643862946
        -0.7711987713365070430114855602 -0.6436447754360844602797340278
        -0.771504507508519205351004424 0.644064819098720482337491709
        -0.01971312344208848708380728149 -0.002499358459203214380622314746
        0.00001148669549469179351593972637 -0.3163214526368564780980055298
        0.0004078211088580920764544446346 0.3188897436234987362133843455
    """,
}


def limiting_family():
    """Rational enclosures for the two intermediate value arguments."""
    def root(a):
        return 2*a**3*(a+2)-1-2*a

    low, high = Q("0.7712"), Q("0.7713")
    assert root(low) < 0 < root(high)
    a = Box.bound(low, high)
    k = (1+2*a)/6
    for s, sign in [(Box.bound("0.36"), 1), (Box.bound("0.38"), -1),
                    (Box.bound("0.36", "0.38"), None)]:
        c, b, d, e = 2*s+4*(1-a)/3, s**2+2*a+Q(1, 5), s/5, Q(1, 100)-k
        assert (Q(2, 5)-s**2).sign() == 1
        assert c.sign() == (b**2-3*c*d).sign() == 1
        if sign:
            assert (e-b*d/(3*c)+2*b**3/(27*c**2)).sign() == sign
    print("Both limiting brackets and the strict inequalities verified.")


def data(values, radius, sign):
    def coordinate(i):
        a = values[i]
        return Dual(Box.bound(a-radius, a+radius), [int(i == j) for j in range(27)])

    params = list(map(coordinate, range(27)))
    epsilon, v, w, p, q, r, l, m, z = params[:9]
    equations, scores, points, inertia = [], [], [], []
    for i, target in enumerate(HEIGHTS):
        x, y = params[9+2*i:11+2*i]
        h = epsilon*x**4+C*x**3+B*x**2+v*x+w
        h += (p*x**2+q*x+r)*y**2+(l*x**2+m*x+z)*y+y**4
        hx = 4*epsilon*x**3+3*C*x**2+2*B*x+v+(2*p*x+q)*y**2+(2*l*x+m)*y
        hy = 2*(p*x**2+q*x+r)*y+l*x**2+m*x+z+4*y**3
        equations.append(h-sign*target)
        scores.extend([hx, hy])
        points.append((x.value, y.value))
        if radius:
            xx, xy = hx.gradient[9+2*i:11+2*i]
            yx, yy = hy.gradient[9+2*i:11+2*i]
            assert (xy-yx).lo <= 0 <= (xy-yx).hi
            inertia.append(1 if (xx*yy-xy*yx).sign() < 0
                           else (0 if sign*xx.sign() > 0 else 2))
    if radius:
        assert epsilon.value.sign() == sign and p.value.sign() < 0
        assert (p**2-4*epsilon).value.sign() > 0
        for (x, y), (a, b), (c, d) in combinations(points, 3):
            determinant = (a-x)*(d-y)-(b-y)*(c-x)
            assert min(abs(determinant.lo), abs(determinant.hi))*100 > Box.unit
            assert determinant.sign()
        assert len(points) == 9 and comb(len(points), 3) == 84
    equations += scores
    return [v.value for v in equations], [v.gradient for v in equations], inertia


def preconditioner(jac):
    # Floating point only selects rational entries of a trial matrix. Its
    # adequacy, including invertibility, follows from the interval test below.
    with mp.workdps(100):
        matrix = mp.matrix([[mp.mpf(e.lo+e.hi)/(2*Box.unit) for e in row] for row in jac])
        approx = (matrix**-1).tolist()
        return [[Q(int(mp.nint(x*10**82)), 10**82) for x in row] for row in approx]


def verify(sign):
    z = list(map(Q, SEEDS[sign].split()))
    assert len(z) == 27 and len(set(HEIGHTS)) == 9
    # Iterate on rational points. Only the final box estimates prove existence.
    for _ in range(2):
        error, jac, _ = data(z, Q(0), sign)
        inv = preconditioner(jac)
        z = [round_to(a-dot(row, list(map(middle, error))), 70) for a, row in zip(z, inv)]
    radius = Q(1, 10**42)
    value, jac, _ = data(z, Q(0), sign)
    inv = preconditioner(jac)
    _, deriv, indices = data(z, radius, sign)
    error = max(absolute(dot(row, value)) for row in inv)
    norm = max(sum(absolute(a-int(i == j)) for j, a in enumerate(row))
               for i, row in enumerate(matmul(inv, deriv)))
    assert norm*radius+error < radius
    assert norm < Q(1, 10**36) and error < Q(1, 10**69)
    assert indices == ([1, 0, 0, 1, 1, 1, 2, 1, 1] if sign == 1
                       else [0, 1, 1, 0, 1, 1, 1, 2, 2])
    print("Sign", sign, "indices", indices, "contraction", float(norm),
          "displacement", float(error), "all 84 affine triples independent.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    limiting_family()
    verify(1)
    verify(-1)
