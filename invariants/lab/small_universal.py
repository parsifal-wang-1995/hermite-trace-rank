"""Exact small witnesses for universal plane realization at Milnor bounds 1 to 4."""
from math import prod

from sympy import Poly, Rational as Q, cancel, factor, fraction

from minimal_models import family, positive_on, simple_zero, u


def four():
    # Hyperplane normal. At the identity samples have entries 1-u*d_i.
    d = [5, 4, 3, -12]
    assert not sum(d)
    beta = [1-2*u*z for z in d]
    det = cancel(sum(z**2/b for z, b in zip(d, beta))*prod(beta))
    assert det == 2*(5760*u**2-1512*u+97).expand()
    cubic = fraction(cancel(sum(1/b**3 for b in beta)-4))[0]
    assert Poly(det, u).gcd(Poly(cubic, u)).degree() == 0
    for lo, hi in [(Q(1, 10), Q(1, 8)), (Q(1, 8), Q(1, 6))]:
        simple_zero(det, lo, hi)
        for v in d:
            positive_on(1-u*v, lo, hi)
    print("Four entries: two simple folds, opposite transverse signs.")


def five():
    rows = [-3, -1, 1]
    # The cubic coefficient crosses zero simply with nonzero mixed term.
    _, _, cubic, mixed, quartic, _, _ = family(rows)
    lo, hi = Q(1, 9), Q(1, 8)
    simple_zero(cubic, lo, hi)
    positive_on(-mixed, lo, hi)
    positive_on(quartic, lo, hi)
    raw = rows+[Q(3, 2)]
    roots = [a/(1+u*a) for a in raw]
    mean = (sum(roots)+roots[-1])/5
    line = [s-mean for s in roots[:-1]]
    for a in raw:
        positive_on(1+u*a, lo, hi)
    for a in line:
        signed = prod(-b/(a-b) for b in line if b != a)
        positive_on(Q(1, 5)+signed, lo, hi)

    # Find the A4 with negative transverse square in the very same model.
    alpha = [Q(4, 5)]*3+[Q(3, 5)]
    # Scaled derivatives of the denominator in the pencil equation.
    series = [1]
    for k in range(1, 6):
        series.append(factor(sum((-1)**j*c*sum(w*v**(j+1)
            for w, v in zip(alpha, roots)) for j, c in enumerate(series[::-1]))/k))
    lo, hi = -Q(1, 60), -Q(1, 65)
    simple_zero(series[4], lo, hi)
    for v in raw:
        positive_on(1+u*v, lo, hi)
    weights = [cancel(sum((-1)**j*c*s**(3-j) for j, c in enumerate(series[:4]))
                      /prod(s-r for r in roots if r != s)) for s in roots]
    assert not cancel(sum(weights)-1)
    for w in weights:
        positive_on(w, lo, hi)
    positive_on(Q(1, 5)-weights[-1], lo, hi)
    print("Five entries: positive D5 and A4 with negative transverse square.")


if __name__ == "__main__":
    four()
    five()
