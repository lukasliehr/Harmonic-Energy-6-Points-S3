"""Separation by the linear programming bound on S^3 (harmonic potential), with an exact check.

Statement proved by the exact part:  let g = sum_{k=0}^n g_k P_k with rational g_k, g_k >= 0 for k >= 1, where
P_k = U_k / (k+1) are the zonal polynomials of S^3 (Chebyshev polynomials of the second kind, P_k(1) = 1).  If
   (i)  1 - (2 - 2t) g(t) >= 0 on [-1, 1]            (g <= f on [-1, 1)),
   (ii) 1 - (2 - 2t) (g(t) + beta) > 0 on [T, 1]      (f - g > beta on [T, 1)),   beta = Estar - Lambda,
with Lambda = (N^2 g_0 - N g(1)) / 2, then every configuration of N distinct points of S^3 with a pair of inner product
>= T has energy > Estar.   (E >= Lambda + sum over pairs of (f - g) >= Lambda + (f - g)(t_max) > Estar.)

The search (scipy, floating point) proposes g; the check uses rational arithmetic only: both polynomial inequalities
are proved by subdivision in the Bernstein basis with exact coefficients.

usage: lp3.py N ESTAR T [degree=16] [out.json]      (search and check)
       lp3.py check FILE.json                        (exact check of a stored certificate)
"""
import json, math, sys
from fractions import Fraction as Fr
import numpy as np


def cheb_u_coeffs(n):
    """Monomial coefficients (integers) of U_0..U_n."""
    U = [[1], [0, 2]]
    for k in range(2, n + 1):
        a = [0] + [2 * c for c in U[-1]]
        b = U[-2] + [0] * (len(a) - len(U[-2]))
        U.append([x - y for x, y in zip(a, b)])
    return U[:n + 1]


def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def bernstein(coef, lo, hi):
    """Exact Bernstein coefficients on [lo, hi] of the polynomial with monomial coefficients coef."""
    n = len(coef) - 1
    w = hi - lo
    # coefficients in s, t = lo + w s
    a = [Fr(0)] * (n + 1)
    for j, c in enumerate(coef):
        for i in range(j + 1):
            a[i] += c * math.comb(j, i) * lo ** (j - i) * w ** i
    return [sum(Fr(math.comb(m, i), math.comb(n, i)) * a[i] for i in range(m + 1)) for m in range(n + 1)]


def positive_on(coef, lo, hi, strict=False, depth=60):
    """Exact proof that the polynomial is >= 0 (or > 0) on [lo, hi]: subdivision, Bernstein coefficients as rationals."""
    stack = [(lo, hi, 0)]
    cells = 0
    while stack:
        a, b, d = stack.pop()
        cells += 1
        bc = bernstein(coef, a, b)
        m = min(bc)
        if m > 0 or (m == 0 and not strict):
            continue
        if d >= depth:
            return False, cells
        mid = (a + b) / 2
        stack.append((a, mid, d + 1))
        stack.append((mid, b, d + 1))
    return True, cells


def search(N, Estar, T, deg, ngrid=6000):
    from scipy.optimize import linprog
    th = np.linspace(0, np.pi, ngrid)
    t = np.unique(np.concatenate([-np.cos(th) * 0.99975 - 0.00025, [-1.0, 0.9995]]))
    t = t[(t >= -1) & (t <= 0.9995)]
    U = cheb_u_coeffs(deg)
    P = np.array([np.polynomial.polynomial.polyval(t, np.array(U[k], float)) / (k + 1) for k in range(deg + 1)])
    c = -np.concatenate([[N * N / 2.0 - N / 2.0], -np.full(deg, N / 2.0)])
    r = linprog(c, A_ub=P.T, b_ub=1.0 / (2 - 2 * t), bounds=[(None, None)] + [(0, None)] * deg, method="highs")
    assert r.status == 0
    return r.x


def check(N, Estar, T, g, verbose=True):
    """Exact check of a separation certificate g = (g_0, ..., g_n) (rationals).  Returns True if it proves:
    every configuration of N distinct points of S^3 with a pair of inner product >= T has energy > Estar."""
    deg = len(g) - 1
    if not all(x >= 0 for x in g[1:]):
        return False
    U = cheb_u_coeffs(deg)
    gm = [Fr(0)] * (deg + 1)                                   # monomial coefficients of g
    for k in range(deg + 1):
        for i, c in enumerate(U[k]):
            gm[i] += g[k] * Fr(c, k + 1)
    Lam = (N * N * g[0] - N * sum(g)) / 2                       # P_k(1) = 1, so g(1) = sum of the g_k
    beta = Estar - Lam
    p1 = [Fr(1)] + [Fr(0)] * (deg + 1)
    m = poly_mul([Fr(2), Fr(-2)], gm)
    p1 = [a - b for a, b in zip(p1, m)]                         # 1 - (2-2t) g
    gb = list(gm)
    gb[0] += beta
    m2 = poly_mul([Fr(2), Fr(-2)], gb)
    p2 = [a - b for a, b in zip([Fr(1)] + [Fr(0)] * (deg + 1), m2)]   # 1 - (2-2t)(g + beta)
    ok1, c1 = positive_on(p1, Fr(-1), Fr(1))
    ok2, c2 = positive_on(p2, T, Fr(1), strict=True)
    if verbose:
        print(f"N = {N}, E* = {Estar}, degree {deg}: Lambda = {float(Lam):.9f}, beta = E* - Lambda = {float(beta):.6f}")
        print(f"  (i)  g <= f on [-1, 1):            {'proved' if ok1 else 'NOT proved'} ({c1} intervals)")
        print(f"  (ii) f - g > beta on [{T}, 1):  {'proved' if ok2 else 'NOT proved'} ({c2} intervals)")
        print(f"RESULT separation N={N}: E <= {Estar} implies all inner products < {T}: {'PROVED' if ok1 and ok2 else 'NOT PROVED'}")
    return bool(ok1 and ok2)


def check_file(path, verbose=True):
    d = json.load(open(path))
    return check(int(d["N"]), Fr(d["Estar"]), Fr(d["T"]), [Fr(x) for x in d["g"]], verbose), d


def main():
    if sys.argv[1] == "check":                                   # lp3.py check FILE.json: exact check only
        ok, _ = check_file(sys.argv[2])
        sys.exit(0 if ok else 1)
    N, Estar, T = int(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3])
    deg = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    out = sys.argv[5] if len(sys.argv) > 5 else None
    gf = search(N, float(Estar), float(T), deg)
    den = 1 << 40
    # rational coefficients: slightly smaller than the floating-point solution, so that g < f strictly
    g = [Fr(int(math.floor(gf[0] * den)), den) - Fr(1, 10 ** 6)] + [Fr(max(0, int(math.floor(x * (1 - 1e-6) * den))), den) for x in gf[1:]]
    ok = check(N, Estar, T, g)
    if out:
        Lam = (N * N * g[0] - N * sum(g)) / 2
        json.dump(dict(N=N, Estar=str(Estar), T=str(T), degree=deg, g=[str(x) for x in g], Lambda=str(Lam), proved=ok),
                  open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
