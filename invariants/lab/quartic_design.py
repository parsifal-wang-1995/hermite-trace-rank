"""Check the quartic sparse design with exact rational directions.

The symbolic inequalities are in the dimension k. The finite examples
use rational approximations to the two radii followed by exact moment
matching, so they do not rely on roundoff in a positivity test.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, isqrt, prod
from collections import Counter

from sympy import Matrix, Rational as Q, Poly, cancel, symbols


def inequalities():
    u = symbols('u')
    k = u+2
    n = prod(k+i for i in range(1,5))/24
    r, R = k/2, n/2-k*k+k/2
    A, B = Q(1,4)-(k-1)/(24*r), (4-k)/24
    outer = cancel((B-r*A)/(R*(R-r)))
    inner = cancel((R*A-B)/(r*(R-r)))
    origin = Q(3,4)-k*(outer+inner)-k*(k-1)/(48*r**2)
    assert cancel(outer + (k-1)/(8*R*(R-r))) == 0
    assert cancel(outer*R+inner*r-A) == 0
    assert cancel(outer*R**2+inner*r**2-B) == 0
    for expr in (R-r, outer+1/(2*n), inner, origin, R-r-n/5, n-10*(k-1)):
        a,b = cancel(expr).as_numer_denom()
        for poly in (a,b):
            p = Poly(poly, u)
            assert p.nth(0) > 0 and min(p.all_coeffs()) >= 0
    print("All dimension-dependent positivity inequalities verified by coefficients.")


def sqrt_lower(x):
    n, d = x.as_numer_denom()
    return Q(isqrt(int(n)*10**16//int(d)),10**8)


def design(k, eps=Q(1,10), h=Q(1,10000)):
    n = comb(k+4,4)
    inner = sqrt_lower(Q(k,2))
    outer = sqrt_lower(Q(n,2)-k*k+Q(k,2))
    # Group points by their exact set of nonzero coordinates.
    groups = {}
    def insert(ids, vals):
        assert all(vals)
        groups.setdefault(ids,[]).append(dict(zip(ids,vals)))
    for ids in combinations(range(k),4):
        insert(ids,[h*h]*4)
    for ids in combinations(range(k),3):
        for signs in [(1,1,1),(-1,1,1),(1,-1,1),(1,-1,-1)]:
            insert(ids,[h*x for x in signs])
    def partial(powers):
        return sum(prod(v[i] for i in powers) for s,points in groups.items()
                   if set(powers)<=set(s) for v in points)
    for i,j in combinations(range(k),2):
        cross = partial((i,j))
        for x,y in product([-inner,inner],repeat=2):
            insert((i,j),[x-cross/inner if x == y == inner else x,y])
        insert((i,j),[eps,eps])
        insert((i,j),[2*eps,-eps/2])
        assert partial((i,j)) == 0
    for i in range(k):
        center = partial((i,))
        for x in (inner, -inner, outer-center, -outer):
            insert((i,),[x])
        assert partial((i,)) == 0
    insert((),[])
    assert sum(map(len,groups.values())) == n
    return groups


def multinomial(power):
    return factorial(len(power))//prod(factorial(n) for n in Counter(power).values())


def check(k):
    n = comb(k+4,4)
    groups = design(k)
    mu = Counter()
    for ids, pts in groups.items():
        for degree in (1,2,3,4):
            for a in combinations_with_replacement(ids,degree):
                mu[a] += Q(1,n)*sum(prod(v[i] for i in a) for v in pts)
    assert all(mu[i,]==0 for i in range(k))
    assert all(mu[p]==0 for p in combinations(range(k),2))
    def target(a):
        if not a:
            return Q(1)
        res = mu[a]/len(a)
        if len(a)==4 and a[0]==a[1] and a[2]==a[3]:
            res += (1 if a[0]==a[2] else 2)*mu[a[:2]]*mu[a[2:]]/(8*multinomial(a))
        return res
    fitted = Counter()
    all_weights = []
    # Solve decreasing support blocks by exact Gaussian elimination.
    for ids, pts in groups.items():
        powers = [tuple(sorted(ids+a)) for deg in range(5-len(ids))
                  for a in combinations_with_replacement(ids,deg)]
        assert len(pts) == len(powers)
        block = Matrix([[prod(v[i] for i in a) for v in pts] for a in powers])
        w = block.inv()*Matrix([target(a)-fitted[a] for a in powers])
        all_weights.extend(w)
        for degree in range(5):
            for a in combinations_with_replacement(ids,degree):
                fitted[a] += sum(c*prod(v[i] for i in a) for c,v in zip(w,pts))
    assert len(fitted) == n and all(fitted[p] == target(p) for p in fitted)
    assert min(all_weights)>0 and sum(all_weights)==1
    print(f"k={k}, n={n}: exact quartic fit, minimum weight {float(min(all_weights)):.4g}")


if __name__ == "__main__":
    inequalities()
    for k in range(2,9):
        check(k)
