"""High-precision consistency tests. These are not interval certificates."""
from itertools import combinations
from mpmath import mp

from pencil_solver import direction_data, heights, layout, locations, profile, verify


def minors(m):
    n = m.rows
    assert m.cols == n
    count = 0
    for r in range(1,n+1):
        subsets = list(combinations(range(n),r))
        for i in subsets:
            for j in subsets:
                assert mp.det(mp.matrix([[m[a,b] for b in j] for a in i])) > 0
                count += 1
    return count


def check(gaps, groups):
    u, th = heights(gaps, groups)
    d = len(u)
    weights = layout((d+3)//2, groups)
    err = verify(u, th, groups, gaps)
    independent = locations(list(map(mp.tanh,u)),groups)
    assert max(abs(a-b) for a,b in zip(th,independent)) < mp.mpf('1e-32')
    # Derivative of the stationary equations
    A = mp.matrix([[weights[j+1]/mp.cosh(x-y)**2 for j,y in enumerate(th)] for x in u])
    H = mp.diag([profile(x, th, weights)[2] for x in u])
    B = -(A**-1)*H
    for i in range(d):
        assert abs(mp.fsum(B[i,j] for j in range(d))-1) < mp.mpf('1e-32')
        assert abs(mp.fsum(B[j,i] for j in range(d))-1) < mp.mpf('1e-32')
    checks = minors(B)
    G = mp.matrix([[(-1)**i * weights[j+1] * (mp.tanh(u[i+1]-th[j])-mp.tanh(u[i]-th[j]))
                    for j in range(d)] for i in range(d-1)])
    # Keep the first node fixed, using the other spacings as coordinates.
    T = mp.matrix([[int(i>j) for j in range(d-1)] for i in range(d)])
    J = (G*T)**-1
    checks += minors(J)
    print(f"{d} directions: {checks} minors positive, direct residual {mp.nstr(err,4)}")


if __name__ == "__main__":
    mp.dps = 80
    for raw, groups in [(["0.2","0.3"],[2,3,1]), (["0.1","0.1","0.2","0.2"],None),
                        (["0.003","0.01","0.01","0.003"],[1,2,2,1])]:
        check(list(map(mp.mpf,raw)),groups)
    for raw in (["0"], ["-0.2"]*3, ["-0.8","-0.8","0","0","0"]):
        q = list(map(mp.mpf,raw))
        theta = locations(q)
        verify(list(map(mp.atanh,q)), theta)
    x, w = direction_data(locations([mp.mpf("-0.5"), mp.zero, mp.mpf("0.5")]))
    assert abs(x[1]) < mp.mpf("1e-50") and abs(w[1]-mp.mpf(8)/11)<mp.mpf("1e-50")
    print("Repeated roots and the rational three-direction formula checked.")
