"""Six points on S^3: the typed three-point certificates of the source in the normal form of the Lean checkers.

A certificate of the source (`certificates/NAME.cert.json`, format `t3-cert-1`, read with the class `Book` of the
checker of the source) is rewritten into the data that the checkers of `CAP/Wsos` read (reference: `certgen/wsos.py`
of the library):

* the classes of the source and one further class without points (the *phantom* class `ph`), which the share
  equation uses for the rows of a root: a Gram matrix has zero rows there, so the rooted forms at pairs (root, point)
  vanish and the sums over the pairs of points other than the root remain, as in the source;
* the rooted blocks `F = Y Y^T / 4^sF` in the basis of the monomials, with integer matrices `Y` (the blocks of the
  source in the basis of the Chebyshev polynomials of the intervals, converted exactly and rounded);
* the free shares in the basis of the monomials, with dyadic coefficients (rounded);
* for every pair type a pair polynomial `H` with dyadic coefficients: `H = Hf - Q`, where `Hf` is a polynomial
  minorant of `f(t) = 1 / (2 - 2 t)` on the interval of the pair type and `Q` is the penalty of the pair type with
  a dyadic weight just below the weight of the source;
* boxes with dyadic end points that contain the intervals;
* the layout of the tensor product: the monomial `x^a y^b z^c` stands at the slot `a + (D+1) b + (D+1)^2 c`.

Rounding changes the certificate; the Lean theorems state what the rounded data prove.
"""
import math
import sys
from fractions import Fraction as Fr

from certgen import wsos as K

sys.setrecursionlimit(100000)


def cheb_mono(lo, hi, n):
    """The coefficients of `T_i(xi(w))`, `xi = (2 w - lo - hi) / (hi - lo)`, in the monomials `w^e`, `i, e <= n`."""
    a = Fr(2) / (hi - lo)
    b = -(lo + hi) / (hi - lo)
    T = [[Fr(1)], [b, a]]
    for i in range(2, n + 1):
        new = [Fr(0)] * (i + 1)
        for e, c in enumerate(T[-1]):
            new[e] += 2 * b * c
            new[e + 1] += 2 * a * c
        for e, c in enumerate(T[-2]):
            new[e] -= c
        T.append(new)
    return [t + [Fr(0)] * (n + 1 - len(t)) for t in T[:n + 1]]


def minorant(lo, hi, deg):
    """A polynomial `p` of degree at most `deg` with rational coefficients and `p <= f = 1 / (2 - 2 t)` on `[lo, hi]`:
    the Hermite interpolation polynomial of `f` with a simple node at `lo` and double nodes inside. Its error is
    `f^(deg+1)(s) / (deg+1)! * (t - lo) * prod (t - t_i)^2 >= 0`, since all derivatives of `f` are positive."""
    nd = deg // 2
    nodes = [lo]
    for i in range(nd):
        th = math.pi * (2 * i + 1) / (2 * nd)
        x = (lo + hi) / 2 + (hi - lo) / 2 * Fr(math.cos(th)).limit_denominator(10 ** 6)
        x = min(max(x, lo), hi)
        nodes += [x, x]
    nodes = nodes[:deg + 1]
    n = len(nodes)
    f = lambda t: 1 / (2 - 2 * t)
    f1 = lambda t: 2 / (2 - 2 * t) ** 2
    tab = [[None] * n for _ in range(n)]
    for i in range(n):
        tab[i][0] = f(nodes[i])
    for j in range(1, n):
        for i in range(n - j):
            if nodes[i + j] == nodes[i]:
                tab[i][j] = f1(nodes[i])
            else:
                tab[i][j] = (tab[i + 1][j - 1] - tab[i][j - 1]) / (nodes[i + j] - nodes[i])
    coef = [Fr(0)] * n
    basis = [Fr(1)]
    for j in range(n):
        for k, b in enumerate(basis):
            coef[k] += tab[0][j] * b
        nb = [Fr(0)] * (len(basis) + 1)
        for k, b in enumerate(basis):
            nb[k + 1] += b
            nb[k] -= nodes[j] * b
        basis = nb
    return coef


def box_of(lo, hi, m):
    """Integers `(rho, c)` with `rho >= 1` and `[lo, hi]` inside `[(c - rho) / 2^m, (c + rho) / 2^m]` inside `[-1, 1]`."""
    one = 1 << m
    L = math.floor(lo * one)
    H = math.ceil(hi * one)
    if (L + H) % 2:
        if H < one:
            H += 1
        else:
            L -= 1
    if H == L:
        H += 1
        L -= 1
    assert -one <= L < H <= one, (lo, hi, m)
    return (H - L) // 2, (H + L) // 2


def pack_digits(vals, w, bias=0):
    x = 0
    for i, v in enumerate(vals):
        assert 0 <= v + bias < (1 << w), (v, w)
        x |= (v + bias) << (w * i)
    return x


def penalty_digits(shape, kappa, sP):
    """The digits (at the scale `2^sP`) of the penalty `kt * shape` with a dyadic weight `kt <= kappa`: `shape` is a
    list of integers `s_i` and an integer `den` with shape polynomial `sum s_i t^i / den`; the digits are
    `k * s_i` with `k = floor(2^sP * kappa / den)`. Returns `(digits, k)`; the weight is `kt = k * den / 2^sP`."""
    s, den = shape
    k = (kappa.numerator << sP) // (kappa.denominator * den)
    return [k * x for x in s], k


def shape_of(cs):
    """A penalty polynomial of the source, `sum c_i t^i`, as `(kappa, (s, den))` with `c_i = kappa * s_i / den`,
    integers `s_i` without a common factor and `kappa` the leading coefficient."""
    cs = list(cs)
    while cs and cs[-1] == 0:
        cs.pop()
    if not cs:
        return None
    kappa = cs[-1]
    r = [c / kappa for c in cs]
    den = math.lcm(*[x.denominator for x in r])
    s = [int(x * den) for x in r]
    return kappa, (s, den)


class Normal:
    """The normal form of a certificate of the source and the objects of the reference of the checkers."""

    def __init__(self, book, cert, consts, m=28, sF=44, sP=88, log=print):
        self.book = book
        q = self.q = book.T
        ph = self.ph = q
        Pq = self.Pq = q + 1
        d = self.d = book.K
        D = self.D = 2 * d
        assert book.J == D and book.single == 2
        self.m, self.sF, self.sP = m, sF, sP
        self.sizes = list(book.n) + [0]
        bits = int(cert["bits"])
        nmul = lambda a, b: [max(max(self.sizes[x] - (x == a), 0) - (x == b), 0) for x in range(Pq)]
        self.pcnt = lambda a, b: self.sizes[a] * max(self.sizes[b] - (b == a), 0)
        # ---- the rooted blocks
        Y = {}
        for a in range(q):
            for k in range(d + 1):
                n = d - k
                N = Pq * (n + 1)
                sl, _ = book.slots[(a, k)]
                L = [[int(z) for z in row] for row in cert["L"][f"{a},{k}"]]
                ncol = len(L[0]) if L and L[0] else 0
                Yh = [[Fr(0)] * ncol for _ in range(N)]
                for beta, (pos, qc) in sl.items():
                    lo, hi = book.iv[(min(a, beta), max(a, beta))]
                    C = cheb_mono(lo, hi, n)
                    for i in range(qc):
                        for e in range(n + 1):
                            if C[i][e] != 0:
                                row = Yh[beta * (n + 1) + e]
                                for c in range(ncol):
                                    row[c] += C[i][e] * L[pos + i][c]
                Y[a, k] = [[round(x * (1 << sF) / (1 << bits)) for x in row] for row in Yh]
        for k in range(d + 1):
            Y[ph, k] = [[] for _ in range(Pq * (d - k + 1))]
        self.Y = Y
        self.rb = max((abs(x).bit_length() for Ym in Y.values() for row in Ym for x in row), default=0) + 1
        # ---- pair types: boxes, last classes, free shares, penalties, pair polynomials
        self.box, self.last, self.pfree, self.H, self.Hq, self.Qd, self.kq, self.shape, self.iv = {}, {}, {}, {}, {}, {}, {}, {}, {}
        den = 1 << bits
        for a in range(q):
            for b in range(a, q):
                if self.pcnt(a, b) == 0:
                    continue
                lo, hi = book.iv[(a, b)]
                self.iv[a, b] = (lo, hi)
                self.box[a, b] = box_of(lo, hi, m)
                mu = nmul(a, b)
                self.last[a, b] = max(x for x in range(Pq) if mu[x] > 0)
                assert self.last[a, b] == book.c0[(a, b)], "the residual class of the source is not the last class"
                C = cheb_mono(lo, hi, D)
                for x in range(self.last[a, b]):
                    if mu[x] > 0:
                        s = [int(z) for z in cert["shares"][f"{a},{b},{x}"]]
                        co = [sum(Fr(s[j], den) * C[j + 1][e] for j in range(D)) for e in range(D + 1)]
                        self.pfree[a, b, x] = [round(c * (1 << sP)) for c in co]
                # the penalty with a dyadic weight
                sh = shape_of(book.pen.get((a, b), []))
                if sh is None:
                    Qd, kq = [0] * (D + 1), 0
                    self.shape[a, b] = None
                else:
                    kappa, shape = sh
                    Qd, kq = penalty_digits(shape, kappa, sP)
                    Qd = Qd + [0] * (D + 1 - len(Qd))
                    self.shape[a, b] = (kappa, shape)
                # the minorant of f: rounded down, then lowered by the sum of the rounding errors
                hf = minorant(lo, hi, D)
                hq = [math.floor(c * (1 << sP)) for c in hf]
                hq[0] -= D + 1
                self.Hq[a, b] = hq
                self.Qd[a, b], self.kq[a, b] = Qd, kq
                self.H[a, b] = [x - y for x, y in zip(hq, Qd)]
        coefs = [x for l in list(self.pfree.values()) + list(self.H.values()) + list(self.Hq.values()) + list(self.Qd.values()) for x in l]
        self.wP = max(abs(x).bit_length() for x in coefs) + 1
        # ---- the Gram matrices
        graw = {key: [[sum(Ym[p1][r] * Ym[p2][r] for r in range(len(Ym[0]) if Ym and Ym[0] else 0)) for p2 in range(len(Ym))]
                      for p1 in range(len(Ym))] for key, Ym in Y.items()}
        rmax = max((len(Ym[0]) if Ym and Ym[0] else 0) for Ym in Y.values())
        self.wG = 2 * self.rb - 2 + rmax.bit_length() + 1
        assert max(abs(x).bit_length() for Gm in graw.values() for row in Gm for x in row) < self.wG
        Br = 1 << (self.rb - 1)
        self.cols = {key: [pack_digits([Ym[row][r] for row in range(len(Ym))], self.rb, Br)
                           for r in range(len(Ym[0]) if Ym and Ym[0] else 0)] for key, Ym in Y.items()}
        self.gram = {key: pack_digits([Gm[p1][p2] for p2 in range(len(Gm)) for p1 in range(len(Gm))], self.wG, 1 << (self.wG - 1))
                     for key, Gm in graw.items()}
        # ---- the tables of the certificate
        pk = lambda l: pack_digits(list(l) + [0] * (D + 1 - len(l)), self.wP, 1 << (self.wP - 1))
        self.pk = pk
        boxT, HT, lastT, pT = [K.Box(0, 0, 0)] * (Pq * Pq), [0] * (Pq * Pq), [0] * (Pq * Pq), [0] * (Pq ** 3)
        HqT, QT = [0] * (Pq * Pq), [0] * (Pq * Pq)
        for (a, b), (rho, cc) in self.box.items():
            boxT[a * Pq + b] = K.Box(rho, max(cc, 0), max(-cc, 0))
            lastT[a * Pq + b] = self.last[a, b]
            HT[a * Pq + b] = pk(self.H[a, b])
            HqT[a * Pq + b] = pk(self.Hq[a, b])
            QT[a * Pq + b] = pk(self.Qd[a, b])
        for (a, b, x), l in self.pfree.items():
            pT[(a * Pq + b) * Pq + x] = pk(l)
        for a in range(Pq):
            for b in range(a, Pq):
                mu = nmul(a, b)
                lastT[a * Pq + b] = max((x for x in range(Pq) if mu[x] > 0), default=0)
        gramT = [[self.gram[a, k] for k in range(d + 1)] for a in range(Pq)]
        self.tables = dict(n=self.sizes, box=boxT, H=HT, p=pT, last=lastT, gram=gramT, Hq=HqT, Q=QT)
        self.cert = K.certOfLists(Pq, self.sizes, boxT, HT, pT, gramT, lastT)
        # ---- the units
        self.A0 = max(sP, 2 * sF)
        self.aP, self.aF = self.A0 - sP, self.A0 - 2 * sF
        self.Kunit = m * D + self.A0
        self.fd = math.factorial(d)
        self.P = K.Params(W=0, k1=D + 1, k2=(D + 1) ** 2, slots=(D + 1) ** 3, D=D, d=d, m=m, q=Pq, rb=self.rb, wG=self.wG,
                          wP=self.wP, w0=1, wN=1, aP=self.aP, aF=self.aF)
        # ---- the triple types
        self.detW = K.Weight([K.detGen], 0, 0, (lambda i: 0), 0)
        self.types = []
        for pat in book.patterns:
            a, b, c = pat
            MT = self.smult(a, b, c) * self.smult(a, c, b) * self.smult(b, c, a)
            creal = consts[pat]
            c2 = math.floor(creal * self.fd * MT * (1 << self.Kunit))
            X = K.TyX(a, b, c, [self.detW], max(c2, 0), max(-c2, 0), 0, 0)
            self.types.append(dict(type=pat, MT=MT, c2=c2, X=X, count=book.count[pat], creal=Fr(c2, self.fd * MT << self.Kunit)))
        self.M = math.lcm(*[t["MT"] for t in self.types])
        log(f"normal form: classes {self.sizes}, d = {d}, D = {D}, m = {m}, sF = {sF}, sP = {sP}; rb = {self.rb}, wG = {self.wG}, "
            f"wP = {self.wP}, aP = {self.aP}, aF = {self.aF}, unit bits {self.Kunit}")

    def smult(self, a, b, c):
        """The multiplicity of the share of the pair type `(a, b)` for the class `c` (`CAP.Wsos.smult`)."""
        return K.mult(self.cert, a, b, c) if c == self.last[a, b] else 1

    def shareOfX(self, a, b, c):
        C = self.cert
        if c == C.last(a, b):
            return K.Share(K.mult(C, a, b, c), C.H(a, b), K.tab(lambda x: C.p(a, b, x), c), K.tab(lambda x: K.mult(C, a, b, x), c),
                           [K.RootUse(C.gram(a), self.ph, b), K.RootUse(C.gram(b), self.ph, a)])
        return K.Share(1, C.p(a, b, c))

    def tyOfX(self, X):
        C = self.cert
        return K.Ty(C.box(X.a, X.b), C.box(X.a, X.c), C.box(X.b, X.c), self.shareOfX(X.a, X.b, X.c), self.shareOfX(X.a, X.c, X.b),
                    self.shareOfX(X.b, X.c, X.a), K.Rooted(C.gram(X.a), X.b, X.c), K.Rooted(C.gram(X.b), X.a, X.c),
                    K.Rooted(C.gram(X.c), X.a, X.b), X.weights, X.c2p, X.c2n, X.Np, X.Nn)

    def real_poly_eval(self, coeffs, pat, u, v, t):
        """The value of the polynomial with the coefficients `coeffs` (a dictionary of exponents of `x, y, z`) at the
        point with the inner products `u, v, t`, in the unit of the triple type."""
        a, b, c = pat
        xs = []
        for (pa, pb), w in (((a, b), u), ((a, c), v), ((b, c), t)):
            rho, cc = self.box[pa, pb]
            xs.append((w * (1 << self.m) - cc) / rho)
        x, y, z = xs
        tot = Fr(0)
        for (e1, e2, e3), cf in coeffs.items():
            tot += cf * x ** e1 * y ** e2 * z ** e3
        return tot
