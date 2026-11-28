"""Reference of the checks of `CAP/Wsos/TensorKernel.lean` and `CAP/Wsos/ExclKernel.lean`.

Every function has the name and the arguments of a definition of the Lean files and computes the same natural
numbers. The checks of `CAP/Wsos/Kernel.lean` and `CertKernel.lean` are those of `certgen/wsos.py`, the arrays those
of `certgen/bernstein.py`, and the tree those of `bernpair.py`.
"""
from certgen import wsos as K
from certgen import bernstein as B
from certgen.packed import mask, ones, monus, slot

import bernpair as BP


# ----- CAP/Wsos/TensorKernel.lean ------------------------------------------------------------------

def tensorOk(P, n):
    return P.k1 == n + 1 and P.k2 == (n + 1) * (n + 1) and P.slots == (n + 1) ** 3 and P.D <= n


def cubeOk(P, Q):
    return Q.V == P.W and 1 <= Q.aH <= P.W and all(tuple(ax) == (0, 2, 1, 1) for ax in Q.ax)


def biased(P, aH, pM, X):
    return (X + (1 << monus(aH, 1)) * ones(P.W, P.slots)) & monus(pM, 1)


def resPp(P, T, aH):
    pM = 1 << (P.W * P.slots)
    return biased(P, aH, pM, K.residual(P, T))


def genPp(P, T, g, aH):
    pM = 1 << (P.W * P.slots)
    mM = pM - 1
    u = K.aff(pM, mM, T.bu, 1 << P.W)
    v = K.aff(pM, mM, T.bv, 1 << (P.W * P.k1))
    t = K.aff(pM, mM, T.bt, 1 << (P.W * P.k2))
    return biased(P, aH, pM, K.genGo(P, pM, mM, u, v, t, g.deg, g.terms, 0, 0))


def wideX(Pw, G, J, neg, Pp):
    Xp, Xn = B.root(Pw, G, Pp)
    AJ = Pw.A * J
    return Xp + monus(AJ, Xn) if neg == 0 else Xn + monus(AJ, Xp)


def stageOk(Pw, neg, Pp, C, At, r, Vt, x):
    """`CAP.BernPair.stageOk`."""
    if not 1 <= Pw.V:
        return False
    G = B.geom(Pw.n, Pw.V)
    J = B.binom(Pw.n, Pw.V)
    N = (Pw.n + 1) ** 3
    if B.root_ok(Pw, G, J, Pp) is None or Pw.A != C + (At << r):
        return False
    X = wideX(Pw, G, J, neg, Pp)
    CJ = C * J
    if not B.ge_test(Pw.V, N, X, CJ):
        return False
    X1 = monus(X, CJ)
    return B.ge_test(Pw.V, N, (2 * (At << r)) * J, X1) and BP.narrow(Pw.V, Vt, r, Pw.n, X1) == x


def hOk(P, T, Q, C, At, r, Vt, x, Pp=None):
    return (K.flags(P, T) and tensorOk(P, Q.n) and cubeOk(P, Q) and K.bound(P, T, 0, 0) < (1 << monus(Q.aH, 1))
            and stageOk(Q, 0, resPp(P, T, Q.aH) if Pp is None else Pp, C, At, r, Vt, x))


def gOk(P, T, g, Q, C, At, r, Vt, x):
    return (K.flags(P, T) and tensorOk(P, Q.n) and cubeOk(P, Q) and K.genOk(g) and g.deg <= P.D
            and K.nGen(P, g) < (1 << monus(Q.aH, 1)) and stageOk(Q, 1, genPp(P, T, g, Q.aH), C, At, r, Vt, x))


# ----- CAP/Wsos/ExclKernel.lean --------------------------------------------------------------------

def shareOfX(C, ph, a, b, c):
    if c == C.last(a, b):
        return K.Share(K.mult(C, a, b, c), C.H(a, b), K.tab(lambda x: C.p(a, b, x), c), K.tab(lambda x: K.mult(C, a, b, x), c),
                       [K.RootUse(C.gram(a), ph, b), K.RootUse(C.gram(b), ph, a)])
    return K.Share(1, C.p(a, b, c))


def tyOfX(C, ph, X):
    return K.Ty(C.box(X.a, X.b), C.box(X.a, X.c), C.box(X.b, X.c), shareOfX(C, ph, X.a, X.b, X.c), shareOfX(C, ph, X.a, X.c, X.b),
                shareOfX(C, ph, X.b, X.c, X.a), K.Rooted(C.gram(X.a), X.b, X.c), K.Rooted(C.gram(X.b), X.a, X.c),
                K.Rooted(C.gram(X.c), X.a, X.b), X.weights, X.c2p, X.c2n, X.Np, X.Nn)


def zeroBlock(P, G, ph, b):
    N = P.q * (P.d + 1)
    Gr = G >> (P.wG * (ph * (P.d + 1) + N * (b * (P.d + 1))))
    return all(slot(P.wG, Gr, N * j + i) == 1 << (P.wG - 1) for j in range(P.d + 1) for i in range(P.d + 1))


def phOk(P, C, ph):
    return all(zeroBlock(P, K.hd(C.gram(a)), ph, b) for a in range(P.q) for b in range(P.q))


def boundXSides(P, C, xs, sP, M, tp, tq):
    lhs = K.bF(P, M) * (1 << (P.m * P.D + P.aP + sP)) * tp + tq * K.sum3N(lambda a, b, c: K.cTerm(C, xs, M, lambda X: X.c2n, a, b, c), P.q)
    rhs = tq * K.sum3N(lambda a, b, c: K.cTerm(C, xs, M, lambda X: X.c2p, a, b, c), P.q)
    return lhs, rhs


def boundXOk(P, C, xs, sP, M, tp, tq):
    lhs, rhs = boundXSides(P, C, xs, sP, M, tp, tq)
    return 1 <= M and 1 <= tq and K.all3N(lambda a, b, c: K.divOk(C, xs, M, a, b, c), P.q) and lhs < rhs


def digAdd(P, H, Q, Hq):
    return all(slot(P.wP, Hq, j) + (1 << (P.wP - 1)) == slot(P.wP, H, j) + slot(P.wP, Q, j) for j in range(P.D + 1))


def digsOk(w, c, ps, ns, n):
    return all(slot(w, c, j) + K.nth(ns, j) == K.nth(ps, j) + (1 << (w - 1)) for j in range(n + 1))


def signsXOk(P, C, Dm, sP, Hq, Qp, sg):
    return K.all2N(lambda a, b: b < a or K.pcnt(C, a, b) == 0
                   or (K.signOk(P, sP, Hq(a, b), Dm.iv(a, b), sg(a, b)) and digAdd(P, C.H(a, b), Qp(a, b), Hq(a, b))), P.q)
