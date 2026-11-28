"""Six points on S^3: the Lean modules of a typed three-point certificate.

    python n6cert.py LABEL SOURCE_NAME OUT_DIR [--m 28] [--ceps 1e-6] [--max-splits 32] [--per-module 500]

The program reads a certificate of the source (`certificates/SOURCE_NAME.cert.json`) and the constants of its
report (`reports/SOURCE_NAME.report.json`), lowers the constants by `ceps`, rewrites the certificate into the
normal form of the Lean checkers (`n6norm.py`), finds for every triple type a subdivision tree with multipliers
of the Gram determinant (`bernpair.py`), runs the references of all checks, and writes the Lean modules

* `C<LABEL>D`: parameters, rooted blocks with their Gram matrices (`gramOk`), the certificate, the domain, the
  phantom class (`phOk`), the sign conditions with penalties (`signsXOk`), the penalties as polynomials
  (`digsOk`), the claim (`claimOk`), the triple types, the domain check (`domOk`) and the bound (`boundXOk`);
* `C<LABEL>T<abc>`: for the triple type `abc` the parameters of the Bernstein checker, the arrays of the root
  and their tests (`hOk`, `gOk`, `preOk`);
* `C<LABEL>T<abc>P<k>`: the parts of the tree (`partOk`);
* `C<LABEL>S`: the statement module with the theorem `bound` of the certificate.

All numbers in the Lean modules are checked by the Lean kernel; this program and the search are not trusted.
"""
import argparse
import json
import math
import os
import pickle
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.environ.get("N6_SOURCE", os.path.dirname(HERE))          # the folder Certificates/Source
sys.path.insert(0, os.path.join(SRC, "checker"))
sys.path.insert(0, os.environ.get("LEAN4CAP", os.path.expanduser("~/Lean4CAP")))   # for the package `certgen`

import verify3 as V                                   # noqa: E402
from certgen import wsos as K                         # noqa: E402
from certgen import bernstein as BN                   # noqa: E402
from certgen import s3n9_leaves as L9                 # noqa: E402
import n6norm as NF                                   # noqa: E402
import n6ref as R                                     # noqa: E402
import bernpair as BP                                 # noqa: E402
import n6pot                                          # noqa: E402

GEN = "Certificates/Source/convert/n6cert.py"
TSEP = Fr(17, 50)
ESTAR = Fr(13, 2)
VT, RHO, RES = 128, 16, 40
AX = [(0, 2, 1, 1)] * 3
MODROOT = "Certificates.Cells"


def hx(x):
    return 'hex% "' + format(x, "x") + '"' if x > 0xffff else str(x)


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def build(label, src, m, ceps, max_splits, log=print):
    cert = json.load(open(os.path.join(SRC, "certificates", f"{src}.cert.json")))
    rep = json.load(open(os.path.join(SRC, "reports", f"{src}.report.json")))
    book = V.Book(cert)
    consts = {pat: Fr(rep["patterns"][",".join(map(str, pat))]["c"]) - ceps for pat in book.patterns}
    nf = NF.Normal(book, cert, consts, m=m, log=log)
    P, n, C = nf.P, nf.D, nf.cert
    N = (n + 1) ** 3
    ph = nf.ph
    g3 = BN.gsum(3, 1, n) ** 3
    aH = max(K.bound(P, R.tyOfX(C, ph, t["X"]), 0, 0).bit_length() for t in nf.types) + 2
    aHg = K.nGen(P, K.detGen).bit_length() + 2
    Vw = (((1 << aH) * g3) << (3 * (n + 1))).bit_length() + 2
    Vw += -Vw % 8
    P.W = Vw
    assert K.paramsOk(P) and R.tensorOk(P, n)
    Gw, Jw = BN.geom(n, Vw), BN.binom(n, Vw)
    Jws = BN.unpack_all(Vw, Jw, N)
    mx = lambda X: max(-(-x // j) for x, j in zip(BN.unpack_all(Vw, X, N), Jws))

    def stage(Q, neg, Pp, r):
        """the parameters `(A, C, At)` of the root for the data `Pp`, and the narrow array"""
        Yp, Yn = BN.root(Q, Gw, Pp)
        if neg:
            Yp, Yn = Yn, Yp
        beta = [x - y for x, y in zip(BN.unpack_all(Vw, Yp, N), BN.unpack_all(Vw, Yn, N))]
        At = (max(-(-abs(bv) // j) for bv, j in zip(beta, Jws)) >> r) + 2
        A = max(mx(Yp), mx(Yn), At << r)
        Cc = A - (At << r)
        X1 = Yp + (A * Jw - Yn) - Cc * Jw
        return A, Cc, At, BP.narrow(Vw, VT, r, n, X1)

    types = []
    for t in nf.types:
        a, b, c = pat = t["type"]
        tn = "".join(map(str, pat))
        T = R.tyOfX(C, ph, t["X"])
        cache = os.path.join(HERE, "cache", f"{label}_{src}_{m}_{nf.sF}_{nf.sP}_{ceps}_{tn}.pkl")
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        t0 = time.time()
        if os.path.exists(cache):
            Pp = pickle.load(open(cache, "rb"))
        else:
            Pp = R.resPp(P, T, aH)
            pickle.dump(Pp, open(cache, "wb"))
        Ppg = R.genPp(P, T, K.detGen, aHg)
        Qh = BN.Params(n, Vw, aH, 0, 0, AX)
        Qg = BN.Params(n, Vw, aHg, 0, 0, AX)
        unit = nf.fd * t["MT"] << nf.Kunit
        rh = max(unit.bit_length() - 1 - RES, 0)
        rg = max(3 * m - RES, 0)
        Qh.A, Ch, Ath, xh = stage(Qh, 0, Pp, rh)
        Qg.A, Cg, Atg, xg = stage(Qg, 1, Ppg, rg)
        PT = BP.Params(n, VT, Ath, Atg, RHO)
        assert BP.pre_ok(PT), "the arrays of the root do not fit into the slots of the tree"
        log(f"  type {pat}: residual and root {time.time() - t0:.1f} s; Ath {Ath.bit_length()} bits, Atg {Atg.bit_length()} bits")
        t0 = time.time()
        tree, st = BP.search(PT, xh, xg, max_depth=60)
        assert tree is not None, f"no tree for the type {pat}"
        top, parts = BP.cut(tree, max_splits)
        log(f"  type {pat}: c = {float(t['creal']):.9f}; tree {st}; {BP.splits(tree)} splits, {len(parts)} parts ({time.time() - t0:.1f} s)")
        # the references of the Lean checks
        t0 = time.time()
        assert R.hOk(P, T, Qh, Ch, Ath, rh, VT, xh, Pp=Pp), "hOk fails"
        assert R.gOk(P, T, K.detGen, Qg, Cg, Atg, rg, VT, xg), "gOk fails"
        for path, S in parts:
            assert BP.part_ok(PT, path, S, xh, xg), "a part of the tree fails"
        log(f"  type {pat}: reference of the checks accepted ({time.time() - t0:.1f} s)")
        types.append(dict(t, tn=tn, Qh=Qh, Qg=Qg, Ch=Ch, Cg=Cg, rh=rh, rg=rg, PT=PT, xh=xh, xg=xg, top=top, parts=parts,
                          stats=st, splits=BP.splits(tree), depth=BP.depth(tree)))
    # ---- the certificate as a whole
    Pq = nf.Pq
    for a in range(Pq):
        for k in range(nf.d + 1):
            assert K.gramOk(P, nf.d - k, nf.cols[a, k], nf.gram[a, k]), ("gramOk fails", a, k)
    assert R.phOk(P, C, ph)
    assert K.certHoldsFlags(P, C, [t["X"] for t in types]), "the conditions on the tables fail"
    ivT = [K.Ival(0, 0, 0, 0, 0, 0)] * (Pq * Pq)
    for (a, b), (lo, hi) in nf.iv.items():
        ivT[a * Pq + b] = L9.ival(lo, hi)
    dom = K.domOfLists(Pq, ivT, [])
    xs = [t["X"] for t in types]
    assert K.domOk(P, C, dom, xs), "domOk fails"
    signs = [K.Sign(L9.U.Params(0, 0, 0, 0, 0, 0, 0), 0, 0, [], 0)] * (Pq * Pq)
    Tb = nf.tables
    for (a, b), (lo, hi) in nf.iv.items():
        signs[a * Pq + b] = L9.make_sign(P, nf.sP, Tb["Hq"][a * Pq + b], lo, hi)
    Hq = lambda a, b: K.nth(Tb["Hq"], a * Pq + b)
    Qp = lambda a, b: K.nth(Tb["Q"], a * Pq + b)
    assert R.signsXOk(P, C, dom, nf.sP, Hq, Qp, lambda a, b: K.signOf(Pq, signs, a, b)), "a sign condition fails"
    pens = {}
    for (a, b), Qd in nf.Qd.items():
        ps, ns = [max(x, 0) for x in Qd], [max(-x, 0) for x in Qd]
        while ps and ps[-1] == 0 and ns[-1] == 0:
            ps.pop(); ns.pop()
        assert R.digsOk(P.wP, Qp(a, b), ps, ns, P.D)
        pens[a, b] = (ps, ns)
    # the claim
    if nf.q == 1:
        Kiv = {(0, 0): (nf.iv[0, 0][0], TSEP)}
    else:
        lo, hi = nf.iv[0, 0]
        Kiv = {(0, 0): (lo, hi), (0, 1): (lo, TSEP), (1, 1): (lo, TSEP)}
    d9 = dict(P=P, cert=C, dom=dom, tables=dict(n=Tb["n"], cuts=[]))
    claim = L9.make_claim(d9, label, nf.sizes, Kiv, T=TSEP)
    # the bound
    M = nf.M
    Sp = K.sum3N(lambda a, b, c: K.cTerm(C, xs, M, lambda X: X.c2p, a, b, c), Pq)
    Sn = K.sum3N(lambda a, b, c: K.cTerm(C, xs, M, lambda X: X.c2n, a, b, c), Pq)
    bound = Fr(Sp - Sn, K.bF(P, M) << (P.m * P.D + P.aP + nf.sP))
    if bound > ESTAR:
        target = ESTAR
    else:
        eps = Fr(math.ceil((ESTAR - bound) * 10 ** 9) + 1, 10 ** 9)
        target = ESTAR - eps
    tp, tq = target.numerator, target.denominator
    assert R.boundXOk(P, C, xs, nf.sP, M, tp, tq), "the bound does not exceed the target"
    log(f"  bound of the normal form {float(bound):.10f} = 13/2 {float(bound - ESTAR):+.4e}; target {target} = 13/2 {float(target - ESTAR):+.4e}")
    return dict(label=label, src=src, nf=nf, P=P, n=n, aH=aH, aHg=aHg, Vw=Vw, types=types, dom=dom, ivT=ivT, signs=signs,
                pens=pens, claim=claim, M=M, tp=tp, tq=tq, bound=bound, ceps=ceps, m=m)


HEAD = """/-!
{doc}

This file is generated by `{gen}` from the certificate `{src}` of the source. Do not edit.
-/

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

@[expose] public section

namespace N6Cert.C{label}

"""


def module(imports, private, doc, d):
    return ("module\n\n" + "".join(f"public import {x}\n" for x in imports) + "".join(f"import {x}\n" for x in private)
            + HEAD.format(doc=doc, gen=GEN, src=d["src"], label=d["label"]))


def emit(d, out, per_module):
    os.makedirs(out, exist_ok=True)
    label, nf, P = d["label"], d["nf"], d["P"]
    Pq, dd = nf.Pq, nf.d
    Tb = nf.tables
    sizes = {}

    def write(name, text):
        with open(os.path.join(out, name + ".lean"), "w") as f:
            f.write(text)
        sizes[name] = len(text)

    # ------------------------------------------------------------------ the data module
    body = (f"noncomputable def params : CAP.Wsos.Params :=\n  ⟨{P.W}, {P.k1}, {P.k2}, {P.slots}, {P.D}, {P.d}, {P.m}, {P.q}, "
            f"{P.rb}, {P.wG}, {P.wP}, {P.w0}, {P.wN}, {P.aP}, {P.aF}⟩\n\n"
            f"/-- The phantom class: it has no points, and the Gram matrices vanish on its rows. -/\n"
            f"noncomputable def ph : Nat := {nf.ph}\n\n")
    for a in range(Pq):
        for k in range(dd + 1):
            body += (f"noncomputable def y{a}_{k} : List Nat := {lst(hx(c) for c in nf.cols[a, k])}\n"
                     f"noncomputable def g{a}_{k} : Nat := {hx(nf.gram[a, k])}\n"
                     f"theorem gram{a}_{k} : CAP.Wsos.gramOk params {dd - k} y{a}_{k} g{a}_{k} = true := by\n  decide +kernel\n")
        body += f"noncomputable def gram{a} : List Nat := {lst(f'g{a}_{k}' for k in range(dd + 1))}\n"
    body += (f"\n/-- The data of the certificate that belong to classes, to pairs of classes and to shares. -/\n"
             f"noncomputable def cert : CAP.Wsos.Cert :=\n  CAP.Wsos.Cert.ofLists {Pq} {lst(str(x) for x in Tb['n'])}\n"
             f"    {lst(f'⟨{b.rho}, {b.cp}, {b.cn}⟩' for b in Tb['box'])}\n"
             f"    {lst(hx(x) for x in Tb['H'])}\n    {lst(hx(x) for x in Tb['p'])}\n"
             f"    {lst(f'gram{a}' for a in range(Pq))}\n    {lst(str(x) for x in Tb['last'])}\n\n"
             f"theorem ph_ok : CAP.Wsos.phOk params cert ph = true := by\n  decide +kernel\n\n"
             f"/-- The domain of the certificate: the interval `[(lp - ln) / ld, (hp - hn) / hd]` of every pair type. -/\n"
             f"noncomputable def dom : CAP.Wsos.Dom :=\n  CAP.Wsos.Dom.ofLists {Pq}\n"
             f"    {lst(f'⟨{I.lp}, {I.ln}, {I.ld}, {I.hp}, {I.hn}, {I.hd}⟩' for I in d['ivT'])}\n    []\n\n"
             f"/-- The scale of the pair polynomials and of the penalties. -/\n"
             f"noncomputable def sP : Nat := {nf.sP}\n\n"
             f"/-- For every pair type a polynomial `Hq / 2 ^ sP` below the potential `1 / (2 - 2 t)` on its interval, and its\n"
             f"penalty `Q / 2 ^ sP`; the pair polynomial of the certificate is their difference. -/\n"
             f"noncomputable def hqT : List Nat := {lst(hx(x) for x in Tb['Hq'])}\n"
             f"noncomputable def qT : List Nat := {lst(hx(x) for x in Tb['Q'])}\n"
             f"noncomputable def hq (a b : Nat) : Nat := CAP.Wsos.nth hqT (Nat.add (Nat.mul a {Pq}) b)\n"
             f"noncomputable def qp (a b : Nat) : Nat := CAP.Wsos.nth qT (Nat.add (Nat.mul a {Pq}) b)\n")
    sg_lit = lambda S: (f"⟨⟨{S.pp.n}, {S.pp.W}, {S.pp.aH}, {S.pp.V}, {S.pp.s}, {hx(S.pp.off)}, {S.pp.st}⟩, {hx(S.Pp)}, "
                        f"{hx(S.c0)}, {lst(hx(c) for c in S.cuts)}, {hx(S.den)}⟩")
    body += (f"noncomputable def signs : List CAP.Wsos.Sign :=\n  {lst(sg_lit(S) for S in d['signs'])}\n"
             f"noncomputable def sign (a b : Nat) : CAP.Wsos.Sign := CAP.Wsos.signOf {Pq} signs a b\n"
             f"theorem signs_ok : CAP.Wsos.signsXOk params cert dom sP hq qp sign = true := by\n  decide +kernel\n\n")
    for (a, b), (ps, ns) in sorted(d["pens"].items()):
        body += (f"/-- The digits of the penalty of the pair type `({a}, {b})`: positive and negative parts. -/\n"
                 f"noncomputable def qps{a}{b} : List Nat := {lst(hx(x) for x in ps)}\n"
                 f"noncomputable def qns{a}{b} : List Nat := {lst(hx(x) for x in ns)}\n"
                 f"theorem qdig{a}{b} : CAP.Wsos.digsOk params.wP (qp {a} {b}) qps{a}{b} qns{a}{b} params.D = true := by\n"
                 f"  decide +kernel\n")
    c = d["claim"]
    iv_lit = lambda I: f"⟨{hx(I.lp)}, {hx(I.ln)}, {hx(I.ld)}, {hx(I.hp)}, {hx(I.hn)}, {hx(I.hd)}⟩"
    body += (f"\n/-- The claim: the interval of the inner products of every pair type, the witnesses of the cap bounds, and the\n"
             f"separation bound `{c['tp']} / {c['tq']}`. -/\n"
             f"noncomputable def claim : CAP.Wsos.Claim :=\n  CAP.Wsos.Claim.ofLists {Pq}\n"
             f"    {lst(iv_lit(I) for I in c['K'])}\n"
             f"    {lst(f'⟨{w.kind}, {w.w1}, {w.w2}, {hx(w.lp)}, {hx(w.lq)}⟩' for w in c['cap'])}\n"
             f"    []\n    {c['tp']} {c['tq']}\n\n"
             f"theorem claim_ok : CAP.Wsos.claimOk params cert dom claim = true := by\n  decide +kernel\n\n"
             f"/-- The weight of a triple type: it carries no squares; its generator is the Gram determinant. -/\n"
             f"noncomputable def detW : CAP.Wsos.Weight := ⟨[CAP.Wsos.detGen], 0, 0, fun _ => 0, 0⟩\n\n")
    for t in d["types"]:
        a, b, cc = t["type"]
        X = t["X"]
        body += (f"/-- The triple type `({a}, {b}, {cc})` with its constant `c2p - c2n`. -/\n"
                 f"noncomputable def x{t['tn']} : CAP.Wsos.TyX := ⟨{a}, {b}, {cc}, [detW], {hx(X.c2p)}, {hx(X.c2n)}, 0, 0⟩\n")
    body += (f"\n/-- The triple types of the certificate. -/\n"
             f"noncomputable def xs : List CAP.Wsos.TyX := {lst('x' + t['tn'] for t in d['types'])}\n\n"
             f"theorem dom_ok : CAP.Wsos.domOk params cert dom xs = true := by\n  decide +kernel\n\n"
             f"/-- A common multiple of the products of the multiplicities of the triple types. -/\n"
             f"noncomputable def cmul : Nat := {d['M']}\n\n"
             f"/-- The numerator and the denominator of the bound that the certificate proves. -/\n"
             f"noncomputable def tp : Nat := {d['tp']}\nnoncomputable def tq : Nat := {d['tq']}\n\n"
             f"theorem bound_ok : CAP.Wsos.boundXOk params cert xs sP cmul tp tq = true := by\n  decide +kernel\n")
    write(f"C{label}D", module(["CAP.Wsos.TensorKernel", "CAP.Wsos.ExclKernel"], ["CAP.Transport.Hex"],
                               f"# Six points on S³, the certificate of the cell {label}: its data and the checks on the certificate as a whole", d)
          + body + f"\nend N6Cert.C{label}\n")
    # ------------------------------------------------------------------ the triple types
    mods = [f"C{label}D"]
    bern = lambda Q: f"⟨{Q.n}, {Q.V}, {Q.aH}, 0, {hx(Q.A)}, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1⟩"
    for t in d["types"]:
        tn, PT = t["tn"], t["PT"]
        body = (f"/-- The parameters of the Bernstein checker for the residual of the triple type and for the Gram determinant. -/\n"
                f"noncomputable def qh{tn} : CAP.Bernstein.Params := {bern(t['Qh'])}\n"
                f"noncomputable def qg{tn} : CAP.Bernstein.Params := {bern(t['Qg'])}\n\n"
                f"/-- The parameters of the tree: degree, slot width, the offsets of the two arrays, the scale of a multiplier. -/\n"
                f"noncomputable def pt{tn} : CAP.BernPair.Params := ⟨{PT.n}, {PT.V}, {hx(PT.Ah)}, {hx(PT.Ag)}, {PT.rho}⟩\n\n"
                f"/-- The arrays of the root: for the residual `Λ - c`, and for the negative of the Gram determinant. -/\n"
                f"noncomputable def xh{tn} : Nat := {hx(t['xh'])}\n"
                f"noncomputable def xg{tn} : Nat := {hx(t['xg'])}\n\n"
                f"theorem pre{tn}_ok : CAP.BernPair.preOk pt{tn} = true := by\n  decide +kernel\n\n"
                f"theorem h{tn}_ok : CAP.Wsos.hOk params (CAP.Wsos.tyOfX cert ph x{tn}) qh{tn} ({hx(t['Ch'])}) pt{tn}.Ah {t['rh']} pt{tn}.V xh{tn} = true := by\n"
                f"  decide +kernel\n\n"
                f"theorem g{tn}_ok : CAP.Wsos.gOk params (CAP.Wsos.tyOfX cert ph x{tn}) CAP.Wsos.detGen qg{tn} ({hx(t['Cg'])}) pt{tn}.Ag {t['rg']} pt{tn}.V xg{tn} = true := by\n"
                f"  decide +kernel\n")
        name = f"C{label}T{tn}"
        write(name, module([f"{MODROOT}.C{label}D"], ["CAP.Transport.Hex"],
                           f"# Six points on S³, cell {label}: the arrays of the root of the triple type {t['type']}", d)
              + body + f"\nend N6Cert.C{label}\n")
        mods.append(name)
        # the parts, distributed over modules by their numbers of splits
        groups, cur, cnt = [], [], 0
        for i, (path, S) in enumerate(t["parts"]):
            w = len(path) + BP.splits(S) + 1
            if cur and cnt + w > per_module:
                groups.append(cur); cur, cnt = [], 0
            cur.append(i); cnt += w
        if cur:
            groups.append(cur)
        t["groups"] = groups
        for gi, grp in enumerate(groups):
            body = ""
            for i in grp:
                path, S = t["parts"][i]
                eh, eg = f"xh{tn}", f"xg{tn}"
                for a, side in path:
                    eh = f"(CAP.Bernstein.child (CAP.BernPair.bp pt{tn}) {a} {side} {eh})"
                    eg = f"(CAP.Bernstein.child (CAP.BernPair.bp pt{tn}) {a} {side} {eg})"
                body += (f"theorem p{tn}_{i} : CAP.BernPair.partOk pt{tn} {BP.lean_tree(S)}\n    {eh}\n    {eg} = true := by\n"
                         f"  decide +kernel\n")
            name = f"C{label}T{tn}P{gi}"
            write(name, module([f"{MODROOT}.C{label}T{tn}"], [],
                               f"# Six points on S³, cell {label}: parts of the tree of the triple type {t['type']}", d)
                  + body + f"\nend N6Cert.C{label}\n")
            mods.append(name)
    # ------------------------------------------------------------------ the statement module
    body = ""
    for a in range(Pq):
        for k in range(dd + 1):
            body += (f"theorem gramS{a}_{k} : CAP.Wsos.GramHolds params {dd - k} y{a}_{k} g{a}_{k} := "
                     f"CAP.Wsos.gramOk_holds gram{a}_{k}\n")
    body += "\n"

    def good(top, tn):
        if top[0] == "part":
            return f"(CAP.BernPair.part_good pt{tn} hp _ _ _ p{tn}_{top[1]})"
        return f"(CAP.BernPair.split_good pt{tn} hp {top[1]} _ _ {good(top[2], tn)} {good(top[3], tn)})"

    for t in d["types"]:
        tn = t["tn"]
        body += (f"/-- The statement of the tree of the triple type {t['type']}, from its {len(t['parts'])} parts. -/\n"
                 f"theorem good{tn} : CAP.BernPair.Good pt{tn} xh{tn} xg{tn} := by\n"
                 f"  have hp : CAP.BernPair.Pre pt{tn} := CAP.BernPair.pre_of pt{tn} pre{tn}_ok\n"
                 f"  exact {good(t['top'], tn)}\n\n"
                 f"/-- The inequality of the triple type {t['type']}: at every point of its box at which the Gram determinant is\n"
                 f"nonnegative, the left-hand side of the triple type is at least its constant. -/\n"
                 f"theorem lam{tn} : CAP.Wsos.TyHolds params (CAP.Wsos.tyOfX cert ph x{tn}) :=\n"
                 f"  CAP.Wsos.tyHolds_of_pair (g := CAP.Wsos.detGen) ⟨detW, List.mem_cons_self, List.mem_cons_self⟩\n"
                 f"    h{tn}_ok g{tn}_ok rfl rfl pre{tn}_ok good{tn}\n\n")
    chain = "CAP.Wsos.tyAllX_nil params cert ph"
    for t in reversed(d["types"]):
        chain = f"CAP.Wsos.tyAllX_cons lam{t['tn']} ({chain})"
    cases = ""
    for a in range(Pq):
        ys = lst(f"y{a}_{k}" for k in range(dd + 1))
        gs = ", ".join(f"gramS{a}_{k}" for k in range(dd + 1))
        cases += f"    · exact CAP.Wsos.gram_of_all (ys := {ys}) ⟨{gs}, trivial⟩\n"
    npts = sum(nf.sizes)
    body += (f"set_option synthInstance.maxSize 4096 in\n"
             f"/-- The hypotheses of the theorem of the schema on the data of the certificate. -/\n"
             f"theorem holds : CAP.Wsos.CertHoldsX params cert ph xs where\n"
             f"  deg := by decide +kernel\n  gramLen := by decide +kernel\n"
             f"  gram := by\n    intro a ha\n    have ha' : a < {Pq} := ha\n    interval_cases a\n{cases}"
             f"  zero := CAP.Wsos.phOk_sound ph_ok\n"
             f"  last := by decide +kernel\n  ty := {chain}\n  cover := by decide +kernel\n\n"
             f"/-- The sign conditions: on the interval of every pair type the pair polynomial is at most the potential\n"
             f"`1 / (2 - 2 t)` minus the penalty of the pair type. -/\n"
             f"theorem minorant : CAP.Wsos.MinorantX params cert dom sP (CAP.Wsos.penPot params sP qp) :=\n"
             f"  CAP.Wsos.minorantX_of_signs signs_ok\n\n"
             f"/-- **The theorem of the certificate.** For {npts} points of the unit sphere of `ℝ⁴` with classes such that the inner\n"
             f"product of every pair of distinct points lies in the interval of its pair type in the claim, the sum of the\n"
             f"potentials `1 / (2 - 2 t)` minus the penalties over the pairs of points exceeds `tp / tq`. -/\n"
             f"theorem bound {{cls : Fin {npts} → ℕ}} {{x : Fin {npts} → EuclideanSpace ℝ (Fin 4)}}\n"
             f"    (hC : CAP.Wsos.InClaim params.q cert claim.K cls x) :\n"
             f"    (tp : ℝ) / tq < ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),\n"
             f"      CAP.Wsos.penPot params sP qp (min (cls i) (cls j)) (max (cls i) (cls j)) (inner ℝ (x i) (x j)) :=\n"
             f"  CAP.Wsos.bound_claimX holds dom_ok minorant bound_ok claim_ok hC\n\n"
             + n6pot.pot_text(d["pens"], P.D, nf.sP) +
             f"/-- info: 'N6Cert.C{label}.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
             f"#guard_msgs in\n#print axioms bound\n")
    write(f"C{label}S", module(["CAP.Wsos.EnergyX", "CAP.Wsos.Tensor"] + [f"{MODROOT}.{x}" for x in mods], [],
                               f"# Six points on S³, cell {label}: the theorem of the certificate", d)
          + body + f"\nend N6Cert.C{label}\n")
    return sizes, mods + [f"C{label}S"]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("label"); ap.add_argument("source"); ap.add_argument("out")
    ap.add_argument("--m", type=int, default=28)
    ap.add_argument("--ceps", default="1/1000000")
    ap.add_argument("--max-splits", type=int, default=32)
    ap.add_argument("--per-module", type=int, default=600)
    a = ap.parse_args()
    log = lambda *x: print(*x, file=sys.stderr, flush=True)
    t0 = time.time()
    log(f"{a.label} ({a.source}): m = {a.m}, ceps = {a.ceps}")
    d = build(a.label, a.source, a.m, Fr(a.ceps), a.max_splits, log)
    sizes, mods = emit(d, a.out, a.per_module)
    nf = d["nf"]
    info = dict(label=a.label, source=a.source, classes=nf.sizes[:-1], d=nf.d, D=nf.D, m=a.m, ceps=str(a.ceps),
                W=d["Vw"], slots=d["P"].slots, sF=nf.sF, sP=nf.sP, rb=nf.rb, wG=nf.wG, wP=nf.wP,
                bound=str(d["bound"]), bound_float=float(d["bound"]), target=f"{d['tp']}/{d['tq']}",
                types=[dict(type=list(t["type"]), c=str(t["creal"]), c_float=float(t["creal"]), count=t["count"],
                            splits=t["splits"], depth=t["depth"], parts=len(t["parts"]), modules=len(t["groups"]),
                            leaves=t["stats"]["leaves"], outside=t["stats"]["out"]) for t in d["types"]],
                modules=mods, bytes=sum(sizes.values()), seconds=round(time.time() - t0, 1))
    print(json.dumps(info))


if __name__ == "__main__":
    main()
