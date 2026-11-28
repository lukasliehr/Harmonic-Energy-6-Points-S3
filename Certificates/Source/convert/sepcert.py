"""Certificate numbers for S3N6/Separation.lean (exact rationals).

(i)  h(t) = 1 - (2-2t) g(t) = a (1+t)(t-t0)^2 + (1-t)(s2 (t + m)^2 + r),  a, s2, r > 0
(ii) h_chi(t) = 1 - (2-2t)(g(t) + chi) in the Bernstein basis of [T, 1], chi = 13/2 - Lambda + 10^-6.
"""
import json, math, sys
from fractions import Fraction as Fr
d = json.load(open(sys.argv[1]))
g = [Fr(x) for x in d["g"]][:3]
N = 6
Lam = (N * N * g[0] - N * sum(g)) / 2
chi = Fr(13, 2) - Lam + Fr(1, 10**6)
G0, G1, G2 = g[0], g[1] / 2, g[2] / 3          # coefficients of U0, U1, U2
gm = [G0 - G2, 2 * G1, 4 * G2]
def hpoly(c):
    a = [gm[0] + c, gm[1], gm[2]]
    return [1 - 2 * a[0], 2 * a[0] - 2 * a[1], 2 * a[1] - 2 * a[2], 2 * a[2]]
h = hpoly(Fr(0))
def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out
def divlin(p, root):
    """p / (t - root), exact (remainder must vanish)"""
    n = len(p) - 1
    q = [Fr(0)] * n
    r = Fr(0)
    for k in range(n, 0, -1):
        r = p[k] + r * root
        q[k - 1] = r
    rem = p[0] + r * root
    assert rem == 0, rem
    return q
best = None
for den in (10**6, 10**7):
    for k in range(-40, 41):
        t0 = Fr(round(-0.1245290 * den) + k, den)
        a = 1 / (2 * (1 - t0) ** 2)
        first = pmul([Fr(1), Fr(1)], [a * t0 * t0, -2 * a * t0, a])
        R = [x - y for x, y in zip(h, first)]
        S = divlin(R, Fr(1))                       # R = (t - 1) S'  ->  (1 - t) S with S = -S'
        S = [-x for x in S]
        s0, s1, s2 = S
        if s2 <= 0:
            continue
        r = s0 - s1 * s1 / (4 * s2)
        if best is None or r > best[0]:
            best = (r, t0, a, S)
    if best and best[0] > 0:
        break
r, t0, a, S = best
s0, s1, s2 = S
m = s1 / (2 * s2)
print("t0", t0, "a", float(a), "S", [float(x) for x in S], "r", float(r), "m", float(m))
assert r > 0 and s2 > 0 and a > 0
# verify identity
lhs = h
rhs1 = pmul([Fr(1), Fr(1)], [a * t0 * t0, -2 * a * t0, a])
rhs2 = pmul([Fr(1), Fr(-1)], [s2 * m * m + r, 2 * s2 * m, s2])
rhs = [x + y for x, y in zip(rhs1, rhs2)]
assert lhs == rhs
def lcmden(xs):
    L = 1
    for x in xs:
        L = L * x.denominator // math.gcd(L, x.denominator)
    return L
# integer form:  K h = A (1+t)(p t - q)^2 + (1-t)(B (u t + v)^2 + C)
p, q = t0.denominator, t0.numerator           # t - t0 = (p t - q)/p
u, v = m.denominator, m.numerator             # t + m = (u t + v)/u
A_ = a / (p * p); B_ = s2 / (u * u); C_ = r
K = lcmden([A_, B_, C_])
A, B, C = int(A_ * K), int(B_ * K), int(C_ * K)
gcd = math.gcd(math.gcd(A, B), math.gcd(C, K))
K, A, B, C = K // gcd, A // gcd, B // gcd, C // gcd
chk = [K * x for x in h]
r1 = pmul([Fr(1), Fr(1)], pmul([Fr(-q), Fr(p)], [Fr(-q), Fr(p)]))
r2 = pmul([Fr(1), Fr(-1)], [x + y for x, y in zip(pmul([Fr(v), Fr(u)], [Fr(v), Fr(u)]) , [Fr(0)] * 3)])
r2 = [B * x for x in r2]
r2 = [x + y for x, y in zip(r2, [Fr(C), Fr(-C), Fr(0), Fr(0)])]
assert chk == [A * x + y for x, y in zip(r1, r2)]
print("K", K, "A", A, "p", p, "q", q, "B", B, "u", u, "v", v, "C", C)
# (ii) Bernstein on [T,1], T = 17/50:  K2 * 33^3 * h_chi = b0 (50-50t)^3 + 3 b1 (50t-17)(50-50t)^2 + 3 b2 (50t-17)^2 (50-50t) + b3 (50t-17)^3
hc = hpoly(chi)
T = Fr(17, 50)
def bern(coef, lo, hi):
    n = len(coef) - 1
    w = hi - lo
    aa = [Fr(0)] * (n + 1)
    for j, c in enumerate(coef):
        for i in range(j + 1):
            aa[i] += c * math.comb(j, i) * lo ** (j - i) * w ** i
    return [sum(Fr(math.comb(mm, i), math.comb(n, i)) * aa[i] for i in range(mm + 1)) for mm in range(n + 1)]
bc = bern(hc, T, Fr(1))
assert all(x > 0 for x in bc)
K2 = lcmden(bc)
b = [int(x * K2) for x in bc]
# check: h_chi(t) = sum b_k C(3,k) s^k (1-s)^(3-k), s = (50t-17)/33, 1-s = (50-50t)/33
X = [Fr(-17), Fr(50)]; Y = [Fr(50), Fr(-50)]
tot = [Fr(0)] * 4
for k in range(4):
    term = [Fr(math.comb(3, k) * b[k])]
    for _ in range(k):
        term = pmul(term, X)
    for _ in range(3 - k):
        term = pmul(term, Y)
    tot = [x + y for x, y in zip(tot, term)]
assert tot == [K2 * 33 ** 3 * x for x in hc]
print("K2", K2, "b", b)
print("G0", G0, "G1", G1, "G2", G2, "chi", chi, "Lambda", Lam)
print("bound", Lam + chi)
json.dump(dict(K=str(K), A=str(A), p=str(p), q=str(q), B=str(B), u=str(u), v=str(v), C=str(C), K2=str(K2), b=[str(x) for x in b],
               G0=str(G0), G1=str(G1), G2=str(G2), chi=str(chi), Lambda=str(Lam)), open(sys.argv[2], "w"), indent=1)
