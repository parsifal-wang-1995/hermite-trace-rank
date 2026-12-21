"""Real conductor relations, positive two-row combinations and half-branch signs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

from sympy import Matrix, Rational, symbols

from placed import minor_table

t = symbols("t")


def relation(signs):
    """Choose a zero-sum relation of a prescribed nonconstant sign pattern."""
    positive = signs.count(1)
    negative = signs.count(-1)
    assert positive and negative
    return tuple(negative if x > 0 else -positive for x in signs)


def check_decision_cost():
    for n in range(3, 10):
        signatures = set()
        for tail in product((-1, 1), repeat=n-1):
            signs = (1, *tail)
            if -1 not in signs:
                continue
            rho = relation(signs)
            assert sum(rho) == 0
            answers = tuple(-F(rho[0], r) > 0 for r in rho[1:])
            assert (1, *(-1 if pair else 1 for pair in answers)) == signs
            signatures.add(answers)
        assert len(signatures) == 2**(n-1)-1 > 2**(n-2)
    print("All sign classes for 3 through 9 branches distinguished by reference tests.")


def test_relation(rho):
    """Check actual rows of A = R1 + t H + t² O^n, where H = rho^perp."""
    n = len(rho)
    assert sum(rho) == 0 and all(rho)
    # Complete the constant to a basis of H. A last row of order two
    # then supplies a basis of the whole order.
    h = Matrix([rho]).nullspace()
    v = Matrix([[1]*n] + [list(t*u) for u in h[1:]] + [[t**2]+[0]*(n-1)])
    assert v.det() != 0
    gram = v * Matrix.diag(*rho) * v.T / t**2
    assert all(entry.cancel().is_polynomial(t) for entry in gram)
    assert gram.det().cancel().is_nonzero
    base = minor_table(v, t)
    assert all(order == max(0, s.bit_count()-1) + (s == 2**n-1)
               for s, order in base.items())
    inv = v.inv()
    for i, j in combinations(range(n), 2):
        z = -Rational(rho[i], rho[j])
        # Solve the membership condition algebraically, including
        # the sign of the unique slope rather than a finite grid.
        u = symbols("u")
        row = t*(Matrix.eye(n)[i, :] + u*Matrix.eye(n)[j, :])
        coefficients = (row*inv).applyfunc(lambda a: a.cancel())
        assert all((a*t).cancel().is_polynomial(t) for a in coefficients)
        residue = [(a*t).cancel().subs(t, 0) for a in coefficients]
        assert any(a != 0 for a in residue)
        assert all(a.subs(u, z) == 0 for a in residue)
        assert bool(z > 0) == (rho[i]*rho[j] < 0)


def binomial(m, d):
    """Real normalizations for x^m=t^d, with Hessian m x^(m-1)."""
    g = gcd(m, d)
    e, f = m//g, d//g
    # Real irreducible factors x^e = zeta*t^f.
    real = (1,) if g % 2 else (1, -1)
    conductor = f*(m-1) - e + 1
    totals = {-1: 0, 1: 0}
    balance = 0
    for zeta in real:
        # t=alpha*u^e, x=gamma*u^f with gamma^e=zeta*alpha^f.
        alpha, gamma = (1, zeta) if e % 2 else (zeta, 1)
        assert gamma**e == zeta*alpha**f
        rho_sign = alpha * gamma**(m-1)
        if conductor % 2:
            balance += rho_sign
        for side in (-1, 1):
            eta = alpha*side**e
            expected = (gamma*side**f)**(m-1)
            got = eta*rho_sign*side**(conductor-1)
            assert expected == got
            totals[eta] += expected
    assert totals[-1] == totals[1] == m % 2
    assert balance == 0


if __name__ == "__main__":
    check_decision_cost()
    for signs in ((1, 1, -1), (1, 1, 1, -1), (1, 1, -1, -1), (1, -1, 1, -1, -1)):
        test_relation(relation(signs))
    for c in (F(1, 2), F(3, 2)):
        test_relation((-2*(1-c), -2*c, 1, 1))
    print("Six exact conductor hyperplanes, including both covariance chambers.")
    for m, d in product(range(2, 14), range(1, 13)):
        binomial(m, d)
    print("144 binomial families: both real sides and balance checked.")
