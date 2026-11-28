"""Trusted checker for a certificate of the typed three-point bound on S^3 (harmonic potential f(t) = 1/(2-2t)).

It uses nothing from the search programs.  From the rational data of CERT.json it
  1. builds the positive semidefinite matrices F = L L^T (exact, rational);
  2. builds for every pattern (a <= b <= c) the slack function exactly:
        lam(u,v,t) = w_u f(u) + w_v f(v) + w_t f(t) + P(u,v,t),   P in Q[u,v,t],  w rational;
  3. proves the energy identity for this certificate exactly, as an identity of rational functions of the inner
     products (identity_proof), after a quick exact test on random rational configurations of S^3;
  4. proves, for a rational number c_pattern,  lam >= c_pattern  on the domain of the pattern
        {u in I_ab, v in I_ac, t in I_bc, 1 + 2uvt - u^2 - v^2 - t^2 >= 0}
     by subdivision in the Bernstein basis: with D = (2-2u)(2-2v)(2-2t) > 0 and G the Gram determinant, a box is accepted
     if all Bernstein coefficients of  D (lam - c) - mu G D  are >= 0 for some mu >= 0, and dropped if all Bernstein
     coefficients of G D are < 0.  The coefficients of the root box are exact rationals; they are rounded outwards to
     binary64 and every later operation is rounded outwards (nextafter), so the accepted inequalities are rigorous.
The result is the bound   sum_{i<j} f_ab(x_i.x_j) >= sum_pattern N_pattern c_pattern   for all configurations of the cell.

usage: verify3.py CERT.json [--eta 1e-6] [--depth 60] [--out REPORT.json] [--tests 3]
"""
import argparse, hashlib, itertools, json, math, random, sys, time
from fractions import Fraction as Fr
import numpy as np
from flint import fmpq, fmpq_mpoly_ctx

CTX = fmpq_mpoly_ctx.get(("u", "v", "t"), "lex")
GU, GV, GT = CTX.gens()
ONE = CTX.constant(fmpq(1))
ZERO = CTX.constant(fmpq(0))
NINF, PINF = -np.inf, np.inf


def Q(x):
    x = Fr(x)
    return fmpq(x.numerator, x.denominator)


def F_(x):
    return Fr(int(x.p), int(x.q))


# ----------------------------------------------------------------------------- bookkeeping (independent of t3.py)
class Book:
    def __init__(self, cert):
        self.n = [int(s) for s in cert["sizes"]]
        self.T, self.N = len(self.n), sum(self.n)
        self.K, self.J, self.single = int(cert["K"]), int(cert["J"]), int(cert.get("single", 2))
        self.iv = {}
        for k, (lo, hi) in cert["intervals"].items():
            a, b = (int(s) for s in k.split("-"))
            self.iv[(min(a, b), max(a, b))] = (Fr(lo), Fr(hi))
        self.pen = {}
        for k, cs in cert.get("pen", {}).items():
            a, b = (int(s) for s in k.split("-"))
            self.pen[(min(a, b), max(a, b))] = [Fr(c) for c in cs]
        T = self.T
        self.patterns, self.count = [], {}
        for p in itertools.combinations_with_replacement(range(T), 3):
            mult = {c: p.count(c) for c in set(p)}
            if all(self.n[c] >= m for c, m in mult.items()):
                cnt = 1
                for c, m in mult.items():
                    cnt *= math.comb(self.n[c], m)
                self.patterns.append(p)
                self.count[p] = cnt
        assert sum(self.count.values()) == math.comb(self.N, 3)
        self.third, self.c0 = {}, {}
        for a in range(T):
            for b in range(a, T):
                if a == b and self.n[a] < 2:
                    continue
                mc = {c: self.n[c] - (c == a) - (c == b) for c in range(T)}
                mc = {c: m for c, m in mc.items() if m > 0}
                self.third[(a, b)] = mc
                if mc:
                    self.c0[(a, b)] = max(mc, key=lambda c: (mc[c], c))
        self.slots = {}
        for r in range(T):
            for k in range(self.K + 1):
                sl, pos = {}, 0
                for beta in range(T):
                    m = self.n[beta] - (beta == r)
                    if m <= 0:
                        continue
                    full = self.K - k + 1
                    q = min(full, self.single) if m == 1 else full
                    sl[beta] = (pos, q)
                    pos += q
                if pos:
                    self.slots[(r, k)] = (sl, pos)
        # rational data
        den = 1 << int(cert["bits"])
        self.F = {}
        for key, L in cert["L"].items():
            r, k = (int(s) for s in key.split(","))
            sl, size = self.slots[(r, k)]
            assert len(L) == size
            rows = [[int(z) for z in row] for row in L]
            F = [[fmpq(sum(x * y for x, y in zip(rows[i], rows[j])), den * den) for j in range(size)] for i in range(size)]
            self.F[(r, k)] = F                                   # F = L L^T: positive semidefinite by construction
        for key in self.slots:
            assert key in self.F, f"block {key} missing"
        self.sh = {}
        for key, cs in cert["shares"].items():
            a, b, c = (int(s) for s in key.split(","))
            assert len(cs) == self.J
            self.sh[(a, b, c)] = [fmpq(int(z), den) for z in cs]

    # exact polynomials -----------------------------------------------------------------------------------------
    def xi(self, a, b, var):
        lo, hi = self.iv[(min(a, b), max(a, b))]
        return (2 * var - Q(lo + hi)) * Q(1 / (hi - lo))

    def cheb(self, a, b, var, n):
        x = self.xi(a, b, var)
        T = [ONE, x]
        for i in range(2, n + 1):
            T.append(2 * x * T[-1] - T[-2])
        return T[:n + 1]

    def qker(self, p, q, w):
        A = w - p * q
        W = (1 - p * p) * (1 - q * q)
        Qs = [ONE, A]
        for k in range(2, self.K + 1):
            Qs.append(((2 * k - 1) * A * Qs[-1] - (k - 1) * W * Qs[-2]) * fmpq(1, k))
        return Qs[:self.K + 1]

    def s_form(self, r, beta, gamma, p, q, w):
        """s_r(p, q, w; beta, gamma) as a polynomial in the generators p, q, w."""
        Qs = self.qker(p, q, w)
        tot = ZERO
        for k in range(self.K + 1):
            if (r, k) not in self.slots:
                continue
            sl, _ = self.slots[(r, k)]
            pb, qb = sl[beta]
            pg, qg = sl[gamma]
            Pb = self.cheb(r, beta, p, qb - 1)
            Pg = self.cheb(r, gamma, q, qg - 1)
            F = self.F[(r, k)]
            inner = ZERO
            for i in range(qb):
                row = ZERO
                for j in range(qg):
                    c = F[pb + i][pg + j]
                    if c != 0:
                        row = row + c * Pg[j]
                inner = inner + Pb[i] * row
            tot = tot + Qs[k] * inner
        return tot

    def rho(self, r, beta, w):
        tot = ZERO
        for k in range(self.K + 1):
            if (r, k) not in self.slots:
                continue
            sl, _ = self.slots[(r, k)]
            if beta not in sl:
                continue
            pos, q = sl[beta]
            Pw = self.cheb(r, beta, w, q - 1)
            F = self.F[(r, k)]
            inner = ZERO
            for i in range(q):
                row = ZERO
                for j in range(q):
                    row = row + F[pos + i][pos + j] * Pw[j]
                inner = inner + Pw[i] * row
            tot = tot + (1 - w * w) ** k * inner
        return tot

    def penalty(self, a, b, var):
        cs = self.pen.get((min(a, b), max(a, b)), [])
        tot = ZERO
        for i, c in enumerate(cs):
            tot = tot + Q(c) * var ** i
        return tot

    def share(self, ka, kb, third, var):
        """(polynomial part, weight of f(var)) of psi_{ka kb -> third}(var)."""
        key = (ka, kb)
        mc, c0 = self.third[key], self.c0[key]
        TJ = self.cheb(ka, kb, var, self.J)

        def free(c):
            cs = self.sh[(ka, kb, c)]
            tot = ZERO
            for j in range(self.J):
                tot = tot + cs[j] * TJ[j + 1]
            return tot
        if third != c0:
            return free(third), Fr(0)
        m0 = mc[c0]
        tot = -self.penalty(ka, kb, var) - self.rho(ka, kb, var) - self.rho(kb, ka, var)
        for c, m in mc.items():
            if c != c0:
                tot = tot - m * free(c)
        return tot * fmpq(1, m0), Fr(1, m0)

    def slack(self, pat):
        """lam_pat = w[0] f(u) + w[1] f(v) + w[2] f(t) + P(u,v,t)."""
        a, b, c = pat
        P = ZERO
        w = []
        for (ka, kb, third, var) in ((a, b, c, GU), (a, c, b, GV), (b, c, a, GT)):
            p, wt = self.share(ka, kb, third, var)
            P = P + p
            w.append(wt)
        P = P - 2 * (self.s_form(a, b, c, GU, GV, GT) + self.s_form(b, a, c, GU, GT, GV) + self.s_form(c, a, b, GV, GT, GU))
        return P, w


# ----------------------------------------------------------------------------- exact identity test
def rational_sphere_point(rng):
    y = [Fr(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)]
    s = sum(z * z for z in y)
    return [2 * z / (s + 1) for z in y] + [(s - 1) / (s + 1)]


def identity_test(book, slacks, rng):
    """sum_{i<j} f_ab(t_ij) = sum over triples of lam + sum over roots x and ordered pairs y, z != x of s(x; y, z)."""
    types = [a for a in range(book.T) for _ in range(book.n[a])]
    N = book.N
    while True:
        X = [rational_sphere_point(rng) for _ in range(N)]
        G = [[sum(p * q for p, q in zip(X[i], X[j])) for j in range(N)] for i in range(N)]
        if all(G[i][j] != 1 for i in range(N) for j in range(i)):
            break
    f = lambda t: 1 / (2 - 2 * t)

    def ev(poly, *args):
        return F_(poly(*[Q(z) for z in args]))
    lhs = Fr(0)
    for i in range(N):
        for j in range(i + 1, N):
            a, b = sorted((types[i], types[j]))
            pen = sum(c * G[i][j] ** e for e, c in enumerate(book.pen.get((a, b), [])))
            lhs += f(G[i][j]) - pen
    rhs = Fr(0)
    for i, j, k in itertools.combinations(range(N), 3):
        x, y, z = sorted((i, j, k), key=lambda q: types[q])
        pat = (types[x], types[y], types[z])
        P, w = slacks[pat]
        u, v, t = G[x][y], G[x][z], G[y][z]
        rhs += w[0] * f(u) + w[1] * f(v) + w[2] * f(t) + ev(P, u, v, t)
    cache = {}
    for x in range(N):
        for y in range(N):
            for z in range(N):
                if y == x or z == x:
                    continue
                key = (types[x], types[y], types[z])
                if key not in cache:
                    cache[key] = book.s_form(key[0], key[1], key[2], GU, GV, GT)
                rhs += ev(cache[key], G[x][y], G[x][z], G[y][z])
    return lhs == rhs, lhs, rhs


def identity_proof(book, slacks):
    """Exact proof of the energy identity for this certificate, as an identity between rational functions of the
    independent variables t_ij (i < j; no relation between them is used):
        sum_{i<j} [f(t_ij) - q_ab(t_ij)]
            = sum over triples of lam + sum over roots x and ordered pairs (y, z), y != x != z, of s_x(t_xy, t_xz, t_yz),
    where t_yy = 1.  Since lam = w_u f(u) + w_v f(v) + w_t f(t) + P with a polynomial P, the identity holds if
       (a) for every pair, the weights of f(t_ij) in the triples that contain the pair add up to 1, and
       (b) the polynomial  sum_triples P + sum_{x,y,z} s + sum_pairs q_ab  in the N(N-1)/2 variables vanishes identically.
    Both are checked exactly.  Returns (ok, number of monomials that were cancelled)."""
    types = [a for a in range(book.T) for _ in range(book.n[a])]
    N = book.N
    var = {}
    for i in range(N):
        for j in range(i + 1, N):
            var[(i, j)] = var[(j, i)] = len(var) // 2
    acc = {}

    def pdict(poly):
        return [(tuple(int(m) for m in mon), c) for mon, c in poly.to_dict().items()]

    def add(pd, vs):
        """adds the polynomial pd(u, v, t) with u, v, t replaced by the variables vs (None stands for the value 1)"""
        for mon, c in pd:
            e = {}
            for m, v in zip(mon, vs):
                if m and v is not None:
                    e[v] = e.get(v, 0) + m
            key = tuple(sorted(e.items()))
            if key in acc:
                acc[key] += c
            else:
                acc[key] = c

    weights = {}
    pd_slack = {pat: pdict(slacks[pat][0]) for pat in slacks}
    for i, j, k in itertools.combinations(range(N), 3):
        x, y, z = sorted((i, j, k), key=lambda q: types[q])
        pat = (types[x], types[y], types[z])
        vs = (var[(x, y)], var[(x, z)], var[(y, z)])
        add(pd_slack[pat], vs)
        for wt, v in zip(slacks[pat][1], vs):
            weights[v] = weights.get(v, Fr(0)) + wt
    cache = {}
    for x in range(N):
        for y in range(N):
            for z in range(N):
                if y == x or z == x:
                    continue
                key = (types[x], types[y], types[z])
                if key not in cache:
                    cache[key] = pdict(book.s_form(key[0], key[1], key[2], GU, GV, GT))
                add(cache[key], (var[(x, y)], var[(x, z)], var[(y, z)] if y != z else None))
    for i in range(N):
        for j in range(i + 1, N):
            a, b = sorted((types[i], types[j]))
            add([((e, 0, 0), Q(c)) for e, c in enumerate(book.pen.get((a, b), []))], (var[(i, j)], None, None))
    ok_w = len(weights) == N * (N - 1) // 2 and all(w == 1 for w in weights.values())
    ok_p = all(c == 0 for c in acc.values())
    return ok_w and ok_p, len(acc)


# ----------------------------------------------------------------------------- Bernstein form
def dense(poly, deg):
    A = np.empty(tuple(d + 1 for d in deg), dtype=object)
    A[...] = Fr(0)
    for mon, c in poly.to_dict().items():
        A[tuple(int(m) for m in mon)] = F_(c)
    return A


def bern_matrix(n, lo, hi):
    """(n+1) x (n+1): monomial coefficients in w -> Bernstein coefficients of degree n on [lo, hi]."""
    w = hi - lo
    S = [[(Fr(math.comb(j, i)) * lo ** (j - i) * w ** i if i <= j else Fr(0)) for j in range(n + 1)] for i in range(n + 1)]
    M = [[(Fr(math.comb(m, i), math.comb(n, i)) if i <= m else Fr(0)) for i in range(n + 1)] for m in range(n + 1)]
    return np.array([[sum(M[m][i] * S[i][j] for i in range(n + 1)) for j in range(n + 1)] for m in range(n + 1)], dtype=object)


def to_bernstein(A, box):
    for ax in range(3):
        B = bern_matrix(A.shape[ax] - 1, box[ax][0], box[ax][1])
        A = np.moveaxis(np.tensordot(B, A, axes=([1], [ax])), 0, ax)
    return A


def to_float(A, down):
    out = np.empty(A.shape)
    for idx, q in np.ndenumerate(A):
        x = float(q)
        if down and Fr(x) > q:
            x = np.nextafter(x, NINF)
        if (not down) and Fr(x) < q:
            x = np.nextafter(x, PINF)
        out[idx] = x
    return out


def split(A, ax, down):
    """Bernstein coefficients on the two halves along axis ax, rounded down (lower bounds) or up (upper bounds)."""
    d = NINF if down else PINF
    B = np.moveaxis(A, ax, 0)
    n = B.shape[0] - 1
    left = np.empty_like(B)
    right = np.empty_like(B)
    left[0] = B[0]
    right[n] = B[n]
    for r in range(1, n + 1):
        B = np.nextafter(0.5 * np.nextafter(B[:-1] + B[1:], d), d)
        left[r] = B[0]
        right[n - r] = B[-1]
    return np.moveaxis(left, 0, ax), np.moveaxis(right, 0, ax)


def accept(Lh, Ug):
    """True if some mu >= 0 makes all coefficients of h - mu g nonnegative (rigorous check with outward rounding)."""
    pos, neg = Ug > 0, Ug < 0
    if (Lh[~(pos | neg)] < 0).any():
        return False
    mu_lo, mu_hi = 0.0, np.inf
    if neg.any():
        r = Lh[neg] / Ug[neg]
        mu_lo = max(0.0, float(r.max()))
    if pos.any():
        if (Lh[pos] < 0).any():
            return False
        mu_hi = float((Lh[pos] / Ug[pos]).min())
    if mu_lo > mu_hi:
        return False
    cands = [mu_lo, mu_lo * (1 + 1e-12) + 1e-300]
    if np.isfinite(mu_hi):
        cands += [0.5 * (mu_lo + mu_hi), mu_hi * (1 - 1e-12)]
    else:
        cands += [2 * mu_lo + 1e-12]
    for mu in cands:
        if mu < 0:
            continue
        T = np.nextafter(mu * Ug, PINF)
        if (np.nextafter(Lh - T, NINF) >= 0).all():
            return True
    return False


def prove_lower(book, pat, P, w, c, depth, log=None):
    """Proves lam_pat >= c on the domain of the pattern. Returns (ok, statistics)."""
    a, b, cc = pat
    box = [book.iv[(a, b)], book.iv[(a, cc)], book.iv[(b, cc)]]
    du, dv, dt = 2 - 2 * GU, 2 - 2 * GV, 2 - 2 * GT
    D = du * dv * dt
    g = Q(w[0]) * dv * dt + Q(w[1]) * du * dt + Q(w[2]) * du * dv + D * P
    h = g - Q(c) * D
    Gd = (1 + 2 * GU * GV * GT - GU * GU - GV * GV - GT * GT) * D
    deg = tuple(max(int(x), int(y)) for x, y in zip(h.degrees(), Gd.degrees()))
    Lh = to_float(to_bernstein(dense(h, deg), box), True)
    Ug = to_float(to_bernstein(dense(Gd, deg), box), False)
    # the float box is carried along only to report where a proof attempt failed
    stack = [(Lh, Ug, 0, tuple((float(lo), float(hi)) for lo, hi in box))]
    stats = dict(cells=0, accepted=0, outside=0, maxdepth=0)
    while stack:
        Lh, Ug, dep, bx = stack.pop()
        stats["cells"] += 1
        stats["maxdepth"] = max(stats["maxdepth"], dep)
        if Ug.max() < 0:
            stats["outside"] += 1
            continue
        if accept(Lh, Ug):
            stats["accepted"] += 1
            continue
        if dep >= depth:
            stats["failed_at_depth"] = dep
            stats["min_coefficient"] = float(Lh.min())
            stats["fail_box"] = [list(iv) for iv in bx]
            return False, stats
        # split along the axis with the largest variation of the coefficients
        var = [float(np.abs(np.diff(Lh, axis=ax)).max()) if Lh.shape[ax] > 1 else 0.0 for ax in range(3)]
        ax = int(np.argmax(var))
        L1, L2 = split(Lh, ax, True)
        U1, U2 = split(Ug, ax, False)
        mid = 0.5 * (bx[ax][0] + bx[ax][1])
        b1 = tuple((bx[i][0], mid) if i == ax else bx[i] for i in range(3))
        b2 = tuple((mid, bx[i][1]) if i == ax else bx[i] for i in range(3))
        stack.append((L1, U1, dep + 1, b1))
        stack.append((L2, U2, dep + 1, b2))
    return True, stats


# ----------------------------------------------------------------------------- numerical scan (not part of the proof)
def cheb_matrix(n, lo, hi):
    """(n+1) x (n+1), rational: monomial coefficients in w -> Chebyshev coefficients in s, where w = (lo+hi)/2 + s (hi-lo)/2."""
    c, r = (lo + hi) / 2, (hi - lo) / 2
    S = [[(Fr(math.comb(j, i)) * c ** (j - i) * r ** i if i <= j else Fr(0)) for j in range(n + 1)] for i in range(n + 1)]
    M = [[Fr(0)] * (n + 1) for _ in range(n + 1)]              # s^i = 2^(1-i) sum_k binom(i,k) T_(i-2k), the T_0 term halved
    for i in range(n + 1):
        for k in range(i // 2 + 1):
            m = i - 2 * k
            M[m][i] += Fr(math.comb(i, k) * 2, 2 ** i) / (2 if m == 0 else 1)
    return np.array([[sum(M[m][i] * S[i][j] for i in range(n + 1)) for j in range(n + 1)] for m in range(n + 1)], dtype=object)


def numeric(P, box):
    """Chebyshev coefficients (binary64) of P in the normalised variables of the box.  The change of basis is exact, so
    the evaluation in floating point is stable also for narrow intervals (the monomial basis in u, v, t is not)."""
    deg = tuple(max(int(d), 0) for d in P.degrees())
    A = dense(P, deg)
    for ax in range(3):
        B = cheb_matrix(A.shape[ax] - 1, box[ax][0], box[ax][1])
        A = np.moveaxis(np.tensordot(B, A, axes=([1], [ax])), 0, ax)
    return A.astype(float)


def lam_float(C, w, p, box):
    lo = np.array([float(b[0]) for b in box])
    hi = np.array([float(b[1]) for b in box])
    s = (2.0 * p - (lo + hi)) / (hi - lo)
    val = np.polynomial.chebyshev.chebval3d(s[:, 0], s[:, 1], s[:, 2], C)
    for i in range(3):
        if w[i]:
            val = val + float(w[i]) / (2.0 - 2.0 * p[:, i])
    return val


_OFF = np.array([(i, j, k) for i in (-1, -0.5, 0, 0.5, 1) for j in (-1, -0.5, 0, 0.5, 1) for k in (-1, -0.5, 0, 0.5, 1)])


def _gram(p):
    return 1 + 2 * p[:, 0] * p[:, 1] * p[:, 2] - p[:, 0] ** 2 - p[:, 1] ** 2 - p[:, 2] ** 2


def _inside(p, lo, hi):
    return (_gram(p) >= -1e-13) & np.all(p >= lo - 1e-15, axis=1) & np.all(p <= hi + 1e-15, axis=1)


def descend(C, w, qbox, q, rounds=14, rad_rel=0.03):
    """Pattern search (floating point) for a local minimum of the slack on the domain, started at q: (value, point)."""
    lo = np.array([float(b[0]) for b in qbox])
    hi = np.array([float(b[1]) for b in qbox])
    best = np.clip(np.array(q, dtype=float), lo, hi)
    bv = float(lam_float(C, w, best[None], qbox)[0])
    rad = rad_rel * (hi - lo)
    for _ in range(rounds):
        cand = np.clip(best[None, :] + _OFF * rad[None, :], lo, hi)
        # candidates that left the Gram region are projected back onto its surface along the third coordinate
        gneg = _gram(cand) < 0
        if gneg.any():
            X, Y = cand[gneg, 0], cand[gneg, 1]
            r = np.sqrt(np.maximum(0.0, (1 - X * X) * (1 - Y * Y)))
            cand[gneg, 2] = np.clip(cand[gneg, 2], X * Y - r, X * Y + r)
        cand = cand[_inside(cand, lo, hi)]
        if len(cand):
            v = lam_float(C, w, cand, qbox)
            i = int(np.argmin(v))
            if v[i] < bv:
                best, bv = cand[i].copy(), float(v[i])
                continue
        rad = rad * 0.5
    return bv, best


def scan_min(book, pat, P, w, n=41, nbest=40, rounds=14):
    """Lowest values of the slack found on the domain of the pattern (floating point): list of (value, point).
    Used only to propose the constant that prove_lower then proves, and by the search to find cuts."""
    a, b, c = pat
    qbox = [book.iv[k] for k in ((a, b), (a, c), (b, c))]
    box = [tuple(float(z) for z in iv) for iv in qbox]
    C = numeric(P, qbox)
    lo = np.array([bx[0] for bx in box])
    hi = np.array([bx[1] for bx in box])
    g = [np.unique(np.concatenate([np.linspace(l, h, n), 0.5 * (l + h) + 0.5 * (h - l) * np.cos(np.pi * np.arange(n) / (n - 1))]))
         for (l, h) in box]
    A, B, T = (z.ravel() for z in np.meshgrid(*g, indexing="ij"))
    pts = [np.stack([A, B, T], axis=1)]
    # points on the Gram surface: third coordinate from the two others
    for (i, j, k) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        X, Y = (z.ravel() for z in np.meshgrid(g[i], g[j], indexing="ij"))
        for sgn in (-1.0, 1.0):
            Z = X * Y + sgn * np.sqrt(np.maximum(0.0, (1 - X * X) * (1 - Y * Y)))
            q = np.empty((len(X), 3))
            q[:, i], q[:, j], q[:, k] = X, Y, Z
            pts.append(q)
    pts = np.vstack(pts)
    pts = pts[_inside(pts, lo, hi)]
    if len(pts) == 0:
        return []
    vals = lam_float(C, w, pts, qbox)
    order = np.argsort(vals)
    chosen = []
    for idx in order[:200000]:
        if len(chosen) >= nbest:
            break
        # starting points at least 5 per cent of the box apart, so that they do not all fall into one basin
        if all((np.abs(pts[idx] - q) / (hi - lo)).max() > 0.05 for q in chosen):
            chosen.append(pts[idx])
    out = [descend(C, w, qbox, q, rounds) for q in chosen]
    out.sort(key=lambda z: z[0])
    return out


def tight_min(book, pat, P, w, eta=1e-7, depth=45, tries=12):
    """The minimum of the slack as well as floating point can tell: (value, scan list, extra low points, confirmed).
    After the scan the rigorous prover is used as an oracle: if it cannot prove `value - eta`, the box where it gave up
    is searched for a lower value, and so on.  `confirmed` says that the prover accepted value - eta at this depth.
    Nothing here is part of a proof; verify3.main proves its constants with prove_lower separately."""
    a, b, c = pat
    qbox = [book.iv[k] for k in ((a, b), (a, c), (b, c))]
    sm = scan_min(book, pat, P, w)
    if not sm:
        return None, sm, [], False
    C = numeric(P, qbox)
    guess, extra = sm[0][0], []
    den = 1 << 40
    for _ in range(tries):
        ok, st = prove_lower(book, pat, P, w, Fr(math.floor((guess - eta) * den), den), depth)
        if ok:
            return guess, sm, extra, True
        q0 = np.array([0.5 * (iv[0] + iv[1]) for iv in st["fail_box"]])
        cands = [descend(C, w, qbox, q0, rounds=20, rad_rel=r) for r in (1e-4, 3e-3)]
        val, q = min(cands, key=lambda z: z[0])
        if val < guess - 0.5 * eta:
            guess = val
            extra.append(q)
        else:
            return guess, sm, extra, False
    return guess, sm, extra, False


# ----------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--eta", type=float, default=1e-6)
    ap.add_argument("--depth", type=int, default=75)
    ap.add_argument("--tests", type=int, default=2)
    ap.add_argument("--out", default=None)
    ap.add_argument("--only", default=None, help="comma separated pattern, e.g. 0,0,1")
    args = ap.parse_args()
    cert = json.load(open(args.cert))
    t0 = time.time()
    book = Book(cert)
    print(f"{cert['name']}: classes {book.n}, K = {book.K}, {len(book.patterns)} patterns, {len(book.F)} blocks (F = L L^T)", flush=True)
    slacks = {pat: book.slack(pat) for pat in book.patterns}
    print(f"  slack functions built exactly ({time.time() - t0:.1f} s); degrees "
          + ", ".join(f"{pat}:{tuple(int(d) for d in slacks[pat][0].degrees())}" for pat in book.patterns), flush=True)
    rng = random.Random(12345)
    for i in range(args.tests):
        ok, lhs, rhs = identity_test(book, slacks, rng)
        print(f"  identity test {i + 1} on a random rational configuration: {'exact equality' if ok else 'FAILED'}", flush=True)
        if not ok:
            print("    lhs - rhs =", float(lhs - rhs))
            sys.exit(1)
    t1 = time.time()
    ok, nmon = identity_proof(book, slacks)
    print(f"  energy identity as an identity of rational functions of the {book.N * (book.N - 1) // 2} inner products: "
          f"{'PROVED' if ok else 'FAILED'} ({nmon} monomials cancel exactly; {time.time() - t1:.1f} s)", flush=True)
    if not ok:
        sys.exit(1)
    den = 1 << 40
    report = dict(name=cert["name"], sizes=book.n, K=book.K, patterns={}, eta=args.eta, identity_proved=True,
                  cert_sha256=hashlib.sha256(open(args.cert, "rb").read()).hexdigest(),
                  intervals={f"{a}-{b}": [str(lo), str(hi)] for (a, b), (lo, hi) in book.iv.items()},
                  pen={f"{a}-{b}": [str(c) for c in cs] for (a, b), cs in book.pen.items()},
                  Estar=cert.get("Estar"))
    total = Fr(0)
    allok = True
    for pat in book.patterns:
        key = ",".join(map(str, pat))
        if args.only and key != args.only:
            continue
        P, w = slacks[pat]
        guess, sm, extra, conf = tight_min(book, pat, P, w, eta=args.eta)
        if guess is None:
            guess = cert["scan_min"][key]
        if extra:
            print(f"  pattern {pat}: the scan minimum {sm[0][0]:+.9f} was not the minimum; the prover led to {guess:+.9f} "
                  f"near ({extra[-1][0]:.6f}, {extra[-1][1]:.6f}, {extra[-1][2]:.6f})", flush=True)
        eta = args.eta
        ok = False
        for attempt in range(6):
            c = Fr(math.floor((guess - eta) * den), den)
            t1 = time.time()
            ok, st = prove_lower(book, pat, P, w, c, args.depth)
            print(f"  pattern {pat} (x{book.count[pat]}): lam >= {float(c):+.9f} {'PROVED' if ok else 'not proved'} "
                  f"[scan minimum {guess:+.9f}, eta {eta:.1e}; {st['cells']} boxes, {st['accepted']} accepted, {st['outside']} outside, "
                  f"depth {st['maxdepth']}; {time.time() - t1:.1f} s]", flush=True)
            if ok:
                break
            eta *= 8
        allok &= ok
        report["patterns"][key] = dict(c=str(c), proved=ok, count=book.count[pat], **{k: v for k, v in st.items()})
        if ok:
            total += book.count[pat] * c
    report["bound"] = str(total)
    report["bound_float"] = float(total)
    if args.only:
        allok = False                                            # a partial run proves nothing about the cell
    report["all_proved"] = allok
    Es = cert.get("Estar")
    print(f"RESULT {cert['name']}: " + ("every pattern proved; " if allok else "NOT all patterns proved; ")
          + f"sum of f_ab over pairs >= {float(total):.10f}" + (f" = E* - {float(Fr(Es) - total):.3e}" if Es else "")
          + f"   ({time.time() - t0:.0f} s)", flush=True)
    if args.out:
        json.dump(report, open(args.out, "w"), indent=1)


if __name__ == "__main__":
    main()
