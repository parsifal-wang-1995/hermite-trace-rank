"""Symbolic verification of the algebraic calculations in elliptope.tex.

All identities are in rational function fields. The semialgebraic and
compactness arguments are given in the manuscript.
"""

from sympy import Matrix, Poly, Rational, diag, diff, eye, factor, symbols, trace


def zero(expr):
    assert factor(expr) == 0, factor(expr)


def connected():
    x, p, a, b, delta, eps = symbols("x p a b delta eps")
    w1, w2 = symbols("w1 w2")
    l = Matrix([a, b])
    w = Matrix([w1, w2])
    d = 1 - p * p
    px, pp = (Matrix([[1, t], [t, 1]]) for t in [x, p])
    T = diag(-Rational(1, 2), -Rational(1, 2) + delta)
    N = pp + pp * T * pp
    source = pp * T * l
    R = px.inv()
    assert (N.subs(delta, 0) - d / 2 * eye(2)).applyfunc(factor) == Matrix.zeros(2, 2)
    gain = trace((R - pp.inv()) * N.diff(delta))
    zero(gain - (x - p) ** 2 / (1 - x * x))
    E = N.subs(delta, 0)
    U = px - 2 * eps * diag(a * w1, b * w2) - eps**2 * w * w.T
    B = source.subs(delta, 0)
    K = E + eps * (w * w.T - B * w.T - w * B.T)
    # Derivative at epsilon=0 of log det U + trace(U^{-1} K).
    dx = U.diff(eps).subs(eps, 0)
    first = trace(R * dx - R * dx * R * E + R * K.diff(eps))
    c = 1 / (1 - x * x) - d * (1 + x * x) / (2 * (1 - x * x) ** 2)
    W = c * px * l + B
    L = (W.T * R * W)[0]
    zero(first - ((w - W).T * R * (w - W))[0] + L)
    p2 = 4 * p * p / d**2
    zero((diff(2 * x * (x * x - p * p) / (1 - x * x) ** 2, x)).subs(x, -p) - p2)
    rate = factor((L / gain).subs(x, -p))
    zero(rate - (a * a + b * b + 2 * p * a * b) / 4)
    z1 = W.subs(x, -p)
    slope = factor((diff(L, x) - rate * diff(gain, x)).subs(x, -p) / p2)
    zero(slope + (3 + p * p) * a * b / 2)
    det_rate = (2 * p * slope - 2 * l.dot(z1)) / d
    zero(det_rate - p * a * b)
    zero(
        det_rate.subs({p: Rational(1, 2), a: Rational(3, 4), b: Rational(5, 12)})
        - Rational(5, 32)
    )
    print("Connected case. Log-determinant derivative", factor(det_rate))


def separated():
    t, p, s, a, b, v = symbols("t p s a b v")
    d = 1 - p * p
    P, M = 1 + p, 1 - p
    numerator = -2 * s * t * t + (2 * s + a + b * s) * t - b * (2 * s + a)
    zero(
        (diff((2 * s + a - s * t) * t, t) / ((2 * s + a - s * t) * t) - b / t**2)
        * t
        * t
        * (2 * s + a - s * t)
        - numerator
    )
    endpoint = numerator.subs({s: P / 2, a: d / 2, b: d / 2})
    zero(endpoint.subs(t, M))
    zero(diff(endpoint, t).subs(t, M) - P * (1 - M - M * M / 4))
    # Tied determinants, last two scalar equations after clearing t^3.
    D, c, e, A, B = symbols("D c e A B")
    f = D * (2 * t * t - 2 * t + e * (2 - t)) - e * t**3
    g = A * t**3 - D * B * (2 - t)
    h = c * t**3 + e * t * t - D * (t - e)
    j = t**3 - B * t * t - D * B
    av, bv = e + A * v, e + B * v
    sv = D * (t - bv) / t**3
    zero((D - (sv * (2 - t) + av) * t) * t * t - (f - g * v))
    zero((c + bv / t - v - sv) * t**3 - (h - j * v))
    elim = Poly(f * j - g * h, t)
    zero(elim.nth(2) + D**2 * B)
    zero((P**2 / 2 * t - (t - M**2 / 2) * (2 - t)) - (t - M) ** 2)
    print("One-edge case. Coefficient of t^2 in elimination", elim.nth(2))


if __name__ == "__main__":
    connected()
    separated()
