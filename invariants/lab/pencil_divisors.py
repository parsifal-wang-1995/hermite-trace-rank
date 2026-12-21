"""Reduced bifurcation divisors on the small A_mu slices for fixed pencils.

All calculations in the certificate are exact operations on Python integers.
The resultant is evaluated at every interpolation node. Its squarefree part
counts distinct events on an affine parameter line. See the statistics chapter
for the weights, the degree bound and the argument back in characteristic zero.
"""
import argparse
from math import comb, isqrt


P = 10009
PARAMETERS = (2, 3, 5, 7, 11, 13)
EXPECTED = {5: (252, 64), 6: (588, 165), 7: (864, 261), 8: (1620, 518),
            9: (2200, 736), 10: (3630, 1260), 11: (4680, 1675)}
assert all(P % i for i in range(2, isqrt(P)+1))
INV = [0]+[pow(i, -1, P) for i in range(1, P)]


def remainder(a, b):
    """Polynomial remainder. Coefficients are ascending, with no trailing zero."""
    assert b and b[-1]
    a = a.copy()
    n = len(b)
    while len(a) >= n:
        offset = len(a)-n
        factor = a[-1]*INV[b[-1]] % P
        for j, c in enumerate(b):
            a[offset+j] = (a[offset+j]-factor*c) % P
        while a and not a[-1]:
            a.pop()
    return a


def derivative(a):
    return [i*a[i] % P for i in range(1, len(a))]


def resultant(a, b):
    value = 1
    while len(b) > 1:
        m, n = len(a)-1, len(b)-1
        rem = remainder(a, b)
        if not rem:
            return 0
        if m*n % 2:
            value = -value
        value = value*pow(b[-1], m-len(rem)+1, P) % P
        a, b = b, rem
    return value*pow(b[0], len(a)-1, P) % P


def radical_degree(a):
    assert a[-1] and len(a) <= P
    deg = len(a)-1
    b = derivative(a)
    while b:
        a, b = b, remainder(a, b)
    return deg+1-len(a)


def interpolate(vals):
    """Newton interpolation at consecutive field elements starting at zero."""
    diffs = []
    while vals:
        diffs.append(vals[0])
        vals = [(b-a) % P for a, b in zip(vals, vals[1:])]
    poly = [diffs[-1]]
    for k in range(len(diffs)-2, -1, -1):
        # f_k(x) = delta^k f(0) + (x-k) f_{k+1}(x)/(k+1)
        poly = [((b-k*a)*INV[k+1]) % P for a, b in zip(poly+[0], [0]+poly)]
        poly[0] = (poly[0]+diffs[k]) % P
    return poly


def pair_polynomial(mu, r, value, binoms):
    """Pair sums including doubled labels for (mu+1) times the potential."""
    params = list(PARAMETERS[:r])
    params[0 if mu % 2 else 1] = value
    size = comb(mu+1, 2)
    # Equation x^mu + sum eq[j] x^j and the critical height modulo it.
    eq = [(j+1)*c % P for j, c in enumerate(params)]
    height = [(mu-j)*c % P for j, c in enumerate(params)]
    trace = [mu]
    for k in range(1, mu):
        acc = k*eq[mu-k] if mu-k < r else 0
        acc += sum(eq[mu-j]*trace[k-j] for j in range(mu-r+1, k))
        trace.append(-acc % P)

    power = [1]+[0]*(mu-1)
    moments = [mu]
    for _ in range(size):
        coeffs = [0]*(mu+r)
        for j, c in enumerate(height):
            for i, v in enumerate(power):
                coeffs[j+i+1] += c*v
        for i in range(r-1, -1, -1):
            high = coeffs[mu+i] % P
            for j, c in enumerate(eq):
                coeffs[i+j] -= high*c
        power = [v % P for v in coeffs[:mu]]
        moments.append(sum(x*y for x, y in zip(power, trace)) % P)

    # Power sums on the symmetric square, followed by Newton identities.
    sums, coeffs = [size], [1]
    for k in range(1, size+1):
        total = sum(c*moments[i]*moments[k-i] for i, c in enumerate(binoms[k]))
        sums.append((total+pow(2, k, P)*moments[k])*INV[2] % P)
        coeffs.append(-INV[k]*sum(coeffs[k-j]*sums[j] for j in range(1, k+1)) % P)
    return coeffs[::-1]


def check(mu):
    r = (mu+2)//2
    size = comb(mu+1, 2)
    weight = mu if mu % 2 else mu-1
    deg, rad = EXPECTED[mu]
    assert deg*weight == size*(size-1)*(mu+1) and deg < P
    assert rad*weight == (mu*(mu-1)+mu*(mu-1)*(mu-2)//2 +
                          3*(mu+1)*(comb(mu, 3)+comb(mu, 4)))
    binoms = [[comb(k, i) % P for i in range(k+1)] for k in range(size+1)]
    values = []
    for i in range(deg+1):
        q = pair_polynomial(mu, r, i, binoms)
        values.append(resultant(q, derivative(q)))
    polynomial = interpolate(values)
    assert polynomial[-1]
    for i in (0, 1, 2, deg//2, deg-1, deg):
        v = 0
        for c in polynomial[::-1]:
            v = (v*i+c) % P
        assert v == values[i]
    observed = radical_degree(polynomial)
    assert observed == rad
    print(f"mu={mu}  r={r}  degree={deg}  radical degree={observed}", flush=True)


def elimination_check():
    """Optional independent verification on two nodes for each slice."""
    import sympy as sp

    x, y, z = sp.symbols("x y z")
    for mu in EXPECTED:
        r = (mu+2)//2
        size = comb(mu+1, 2)
        binoms = [[comb(i, j) % P for j in range(i+1)] for i in range(size+1)]
        for value in (0, 17):
            params = list(PARAMETERS[:r])
            params[0 if mu % 2 else 1] = value
            f = x**(mu+1)+(mu+1)*sum(c*x**j for j, c in enumerate(params, 1))
            gradient = sp.diff(f, x)/(mu+1)
            h = sp.resultant(gradient, y-f, x)
            ordered = sp.Poly(sp.resultant(h, h.subs(y, z-y), y), z, modulus=P)
            doubled = sp.Poly(sp.expand(2**mu*h.subs(y, z/2)), z, modulus=P)
            result = pair_polynomial(mu, r, value, binoms)
            poly = sp.Poly.from_list(result[::-1], z, modulus=P)
            assert ordered*doubled == poly**2
            assert int(poly.resultant(poly.diff())) % P == resultant(result, derivative(result))
    print("14 independent eliminations verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eliminate", action="store_true", help="also check by SymPy resultants")
    args = parser.parse_args()
    for length in EXPECTED:
        check(length)
    if args.eliminate:
        elimination_check()
