"""Direct stationary interpolation for the reciprocal directions in Part XXVIII.

The rank check works in Q[X]/H, including nonsplit examples. A second
calculation at rational directions checks every maximal minor of each
distinct value space through jet order three. No numerical rank tests.
"""

from itertools import combinations
from math import comb, prod

import sympy as sp
from flint import fmpq, fmpq_mat, fmpq_poly

X = sp.Symbol("X")


def checkpoly(p):
    assert p[0] == 1 and p[1] == 0
    q = sp.Poly(sum(sp.Rational(int(y.p), int(y.q)) * X**i for i, y in enumerate(p)), X)
    assert q.is_sqf and q.count_roots(-sp.oo, sp.oo) == q.degree(), p


def spectra(n, s, p):
    r = n - 2
    if s == 0:
        return sorted([2 * i for i in range(r + 1)] + [r])
    if n == 4:
        if p[3] == 0:
            v = [2, 2, 4]
        else:
            v = [2 if s == 1 else 4, 4, 4]
    elif n == 5:
        T = p**s
        r3 = T[2 * s - 1]
        c2 = int(s == 1 or (p[3] == 0 and r3 == 0))
        c3 = 2 - fmpq_mat([[T[2 * s + 1], r3], [p[3], 0]]).rank()
        v = [2] * c2 + [3] * (c3 - c2) + [4] * (2 - c3) + [5, 6]
    else:
        e = (p**s)[2 * s - 1] == 0
        v = [2 if e else 4, *range(6, 2 * r + 1, 2), r, r + 2]
    return [0] + [2 * r * s + i for i in sorted(v)]


def evals(p, s):
    n = p.degree()
    # At (u,1/u), multiply the derivative (i,j) by u**(i-j)/(i! j!).
    # The row for X**a Y**b is now the same scalar multiple of u**(a-b)
    # in each derivative block, with scalar binom(a,i) binom(b,j).
    r = n - 2
    x = fmpq_poly([0, 1])
    xinv = (1 - p) // x
    assert (x * xinv) % p == 1
    up = {0: fmpq_poly(1)}

    def coeff(e):
        if e not in up:
            up[e] = pow(x if e > 0 else xinv, abs(e)) % p
        return [up[e][j] for j in range(n)]

    rows = []
    ans = []
    jets = [(j - i, i) for j in range(s + 1) for i in range(j + 1)]
    for d in range(2 * r * (s + 1) + 1):
        add = False
        for b in range(d // r + 1):
            if (d - r * b) % 2:
                continue
            a = (d - r * b) // 2
            co = coeff(a - b)
            rows.append([v * comb(a, i) * comb(b, j) for i, j in jets for v in co])
            add = True
        # Rank is monotone. Testing d=0 and d=2rs suffices for the initial plateau.
        if add and (d == 0 or d >= 2 * r * s):
            v = fmpq_mat(rows).rank() - (fmpq_mat([row[n:] for row in rows]).rank() if s else 0)
            ans += [d] * (v - len(ans))
    return ans


def generic(n):
    t = list(range(1, n))
    return prod(fmpq_poly([1, -x]) for x in t + [-sum(t)])


def symmetric(n):
    return prod(fmpq_poly([1, 0, -(i**2)]) for i in range(1, n // 2 + 1))


def series():
    for n in range(4, 11):
        yield generic(n)
    for n in range(4, 11, 2):
        yield symmetric(n)
    yield fmpq_poly([1, 0, -5, 0, 4, fmpq(1, 100)])
    yield fmpq_poly([1, 0, -5, fmpq(1, 1000), 4, fmpq(1, 100)])
    yield fmpq_poly([1, 0, -5, fmpq(1, 1000), 4, fmpq(1, 100), -fmpq(1, 10000)])


def uniform(p, s, roots):
    n = p.degree()
    r = n - 2
    rows = []
    ans = spectra(n, s, p)
    jets = [(j - i, i) for j in range(1, s + 1) for i in range(j + 1)] + [(0, 0)]
    checks = 0
    for d in range(max(ans) + 1):
        for b in range(d // r + 1):
            if (d - r * b) % 2:
                continue
            a = (d - r * b) // 2
            rows.append([u ** (a - b) * comb(a, i) * comb(b, j) for i, j in jets for u in roots])
        if d not in ans:
            continue
        # Putting values last leaves a basis of the derivative kernel's image.
        M, R = fmpq_mat(rows).rref()
        k = sum(i <= d for i in ans)
        V = [row[-n:] for row in M.tolist()[:R] if not any(row[:-n])]
        assert len(V) == k, (s, d, len(V), k)
        for S in combinations(range(n), k):
            assert fmpq_mat([[row[j] for j in S] for row in V]).det(), (n, s, d, S)
            checks += 1
    return checks


def boundary_cases():
    """First an exceptional order at jet three, then a symmetric example."""
    h = list(series())[-1]
    assert h[3] and not (h**3)[5] and h[5]
    for s in range(1, 5):
        assert spectra(6, s, h)[1] == 8 * s + (2 if s in (1, 3) else 4)
    # Check the two scalar factors in the extra conditions for n=5.
    s = sp.Symbol("s")
    a = 2 * s + 1
    assert (
        sp.factor((a - 3) * a * s - (a - 2) * a * s / 2 - a * (a - 1) * (s - 1) / 2 + a * s / 2)
        == 0
    )
    a = 2 * s - 1
    b = -a * (a + 1) / 2
    c = -a * (a + 1) * (a - 1) / 3
    assert (
        sp.factor(
            (a - 3) * b * (s - 1)
            + (a - 1) * (a - 2) * a * s / 6
            - c * (s - 2)
            - a * s * (s - 1) / 3
        )
        == 0
    )
    for n in range(6, 18, 2):
        p = symmetric(n)
        for s in range(1, n // 2 + 1):
            assert not (p**s)[2 * s - 1]
            if s > 1:
                f = p + fmpq_poly([0] * (2 * s - 1) + [1])
                assert (f**s)[2 * s - 1] == s


def main():
    tests = 0
    for p in series():
        checkpoly(p)
        n = p.degree()
        for s in range(5):
            sol = evals(p, s)
            goal = spectra(n, s, p)
            assert sol == goal, (p, s, sol, goal)
            if n >= 6 and s:
                r = n - 2
                assert (2 * s + 1) * n * r - sum(sol) == (2 * s - 1) * r + 2 * (
                    (p**s)[2 * s - 1] == 0
                )
            tests += 1
    print(f"{tests} full Smith lists checked by exact jet ranks.")
    minors = 0
    for n in range(4, 11):
        roots = [fmpq(1, i) for i in range(1, n)] + [fmpq(-2, n * (n - 1))]
        p = generic(n)
        assert all(p(u) == 0 for u in roots)
        minors += sum(uniform(p, s, roots) for s in range(4))
    print(f"{minors} maximal minors checked in the value spaces at rational directions.")
    boundary_cases()
    print("Exceptional coefficients and the symmetry test verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    main()
