"""Covariance ML degree by smoothing the trace of the adjugate.

This computation does not use complete quadrics, Lascoux numbers, a recurrence
in the model dimension, or any likelihood counts as inputs. The two quadrature
routines evaluate the compact incidence numbers by different torus actions.
Only the final comparison imports the published table from complete_quadrics.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod


def tri(n):
    return n*(n+1)//2


def coefficient(numerator, denominator, degree):
    """Coefficient of z^degree in products of (1+w*z) with signed weights."""
    if degree < 0:
        return 0
    poly = [1]+[0]*degree
    for w in numerator:
        for i in range(degree, 0, -1):
            poly[i] += w*poly[i-1]
    for w in denominator:
        for i in range(1, degree+1):
            poly[i] -= w*poly[i-1]
    return poly[-1]


def blocks(weights, labels):
    """D subset W subset U, complement of U, and full flag tangent weights."""
    groups = [[], [], [], []]
    for w, j in zip(weights, labels):
        groups[j].append(w)
    d = groups[0]
    w = d+groups[1]
    u = w+groups[2]
    tangent = [b-a for i in range(3) for j in range(i+1, 4)
               for a in groups[i] for b in groups[j]]
    return d, w, u, groups[3], tangent


def sums(seq):
    return [a+b for a, b in combinations_with_replacement(seq, 2)]


def ordinary(n, s, base=2):
    """A diagonal torus on the entire flag and the projective bundle."""
    codim = tri(n)-1-s
    weights = [base**i for i in range(n)]
    assert len(set(sums(weights))) == tri(n)
    totals = defaultdict(Fraction)
    for labels in product(range(4), repeat=n):
        d, w, u, rest, tangent = blocks(weights, labels)
        i, j, p = len(d), len(w), len(u)
        if j == 0 or tri(p) > s or i+j > n:
            continue
        # The restriction of the sample to D times W is a section of a
        # quotient bundle. The actual sample need not be torus invariant.
        restriction = [-a-b for a, b in combinations_with_replacement(w, 2)
                       if a in d or b in d]
        assert len(restriction) == i*j-comb(i, 2)
        roots = sums(rest)
        cut = 0 if j == 1 else n-1
        for h in roots:
            t = tangent + [h-r for r in roots if r != h]
            dimension = len(t)-len(restriction)-codim
            if dimension < 0:
                continue
            value = coefficient(t, restriction+[h]*codim+[cut*h], dimension)
            numerator = value*prod(restriction)*h**codim
            totals[p, j, i] += Fraction(numerator, prod(t))
    return integer_table(totals)


def elementary(values):
    coeff = [1]
    for v in values:
        coeff.append(0)
        for i in range(len(coeff)-1, 0, -1):
            coeff[i] += v*coeff[i-1]
    return coeff


def complete(values, length):
    coeff = [1]+[0]*length
    for v in values:
        for i in range(1, length+1):
            coeff[i] += v*coeff[i-1]
    return coeff


@cache
def ratio(exponent, cut, degree):
    """Coefficient in (1+z)^exponent / (1+cut*z), allowing a negative exponent."""
    if degree < 0:
        return 0
    vals = 0
    for i in range(degree+1):
        b = comb(exponent, i) if exponent >= 0 else (-1)**i*comb(-exponent+i-1, i)
        vals = b-cut*vals
    return vals


def orthogonal(n, s, base=3):
    """Use S-invariant weights on the flag, after pushing down the projective fiber.

    This allows repeated and zero pair sums. Only isotropic flags are visited.
    """
    codim = tri(n)-1-s
    weights = [a*base**i for i in range(n//2) for a in (1, -1)]
    if n % 2:
        weights.append(0)
    totals = defaultdict(Fraction)
    for labels in product(range(4), repeat=n):
        d, w, u, rest, tangent = blocks(weights, labels)
        i, j, p = len(d), len(w), len(u)
        if j == 0 or tri(p) > s or i+j > n or any(-v in w for v in d):
            continue
        # Remove the normal bundle weights on the isotropic flag base.
        for a, b in combinations_with_replacement(w, 2):
            if a in d or b in d:
                tangent.remove(-a-b)
        roots = sums(rest)
        f, bdim = len(roots), len(tangent)
        dim = bdim+f-1-codim
        if dim < 0:
            continue
        cut = 0 if j == 1 else n-1
        h = complete(roots, bdim)
        answer = 0
        for l, e in enumerate(elementary(roots)):
            if l > min(dim, bdim):
                break
            if not e:
                continue
            for k, t in enumerate(elementary(tangent)):
                if k+l > min(dim, bdim):
                    break
                value = ratio(f-l-codim, cut, dim-k-l)
                answer += (-1)**l*e*t*value*h[bdim-k-l]
        totals[p, j, i] += Fraction(answer, prod(tangent))
    return integer_table(totals)


def integer_table(totals):
    assert all(v.denominator == 1 for v in totals.values())
    return {key: int(v) for key, v in totals.items() if v}


def local(j, b):
    """Euler characteristic of the local Milnor fiber at the singular matrix."""
    if b == 0:
        return (j-1)*((-1)**(tri(j)-1)+int(j == 3))
    return {(2, 1): 1, (3, 2): 2}.get((j, b), 0)


def degree(n, s, *, crosscheck=True, report=False):
    """Degree at matrix size n and *projective* dimension s."""
    if not 0 <= s < tri(n) or n < 1:
        raise ValueError("Use positive size n and 0 <= s < n(n+1)/2")
    if n == 1:
        return 1
    data = ordinary(n, s)
    if crosscheck:
        assert data == orthogonal(n, s)
    deg = n-1
    total = (1-(1-deg)**(s+1))//deg
    if report:
        print("Smooth complement", total)
        print("j b    Euler characteristic      weight      contribution")
    for j in range(1, n):
        for b in range(min(j, n-j)+1):
            euler = sum((-1)**(p-j+i-b)*comb(i, b)*data.get((p, j, i), 0)
                        for p in range(j, n) for i in range(b, min(j, n-j)+1))
            weight = -int(b == 0) if j == 1 else local(j, b)-1
            if report:
                print(f"{j} {b} {euler:>23} {weight:>10} {weight*euler:>19}")
            total += weight*euler
    return (-1)**s*total


def check():
    values = {}
    for n in range(2, 7):
        for s in range(tri(n)):
            target = (n, s) == (6, 16)
            values[n, s+1] = degree(n, s, report=target)
            if target:
                assert ordinary(n, s) == ordinary(n, s, 3) == orthogonal(n, s, 5)
        print("Matrix size", n, [values[n, m] for m in range(1, tri(n)+1)], flush=True)

    # Use the published reference values only after every calculation above.
    from complete_quadrics import TABLE
    differences = [(n, m, ref, values[n, m]) for n in range(2, 7)
                   for m, ref in enumerate(TABLE[n], 1) if ref != values[n, m]]
    assert sum(tri(n)-1 for n in range(2, 7)) == 50
    assert differences == [(6, 17, 5341, 5289)]
    print("Differences from the covariance column (n, m, paper, calculation)", differences)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    check()
