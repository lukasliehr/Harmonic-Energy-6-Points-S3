"""Final check of the proof for six points on S^3 (rational arithmetic only).

It re-checks the separation certificate (lp3.check), the local theorems for the configurations A and B (local3) and the
graph lemma (graphs6), reads the certificates ../certificates/NAME.cert.json together with the reports
../reports/NAME.report.json written by verify3.py, and checks every numerical condition that Section 6 of PROOF.md
uses: that the cells are the cells of the cover argument, that every report belongs to its certificate and proves all
its patterns, and the final inequalities.

usage: assemble.py [KEY=NAME ...]       e.g.  assemble.py III=N6_III_pen1_20      (KEY: LP, I, II, III)
"""
import hashlib, json, os, sys
from fractions import Fraction as Fr

import lp3, local3, graphs6

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CERTS = os.path.join(ROOT, "certificates")
REPORTS = os.path.join(ROOT, "reports")

N, ESTAR = 6, Fr(13, 2)
DEFAULT = dict(LP="LP_N6", I="N6_I_pen1_50", II="N6_II_0,N6_II_1,N6_II_2,N6_II_3", III="N6_III_pen1_20")
SIGMA_A = Fr(23, 200)        # local theorem for A, hypothesis: sum of the squared deviations <= sigma^2
TAU_B = Fr(2, 25)            # local theorem for B, hypothesis: |deviation| <= tau for every pair
DELTA_I = Fr(27, 1250)       # localisation radius in cell I

FAIL = []


def need(cond, text):
    print(("   ok    " if cond else "   FAILED ") + text)
    if not cond:
        FAIL.append(text)
    return cond


def load(name):
    """(certificate data, report) of a cell; the report must belong to the certificate and prove every pattern."""
    cpath, rpath = os.path.join(CERTS, f"{name}.cert.json"), os.path.join(REPORTS, f"{name}.report.json")
    if not (os.path.exists(cpath) and os.path.exists(rpath)):
        need(False, f"{name}: certificate and report exist")
        return None, None
    raw = open(cpath, "rb").read()
    cert, rep = json.loads(raw), json.load(open(rpath))
    need(rep.get("cert_sha256") == hashlib.sha256(raw).hexdigest(), f"{name}: the report belongs to the certificate file (sha256)")
    need(rep.get("all_proved") is True and rep.get("identity_proved") is True, f"{name}: identity proved and every pattern proved")
    iv = {}
    for k, (lo, hi) in cert["intervals"].items():
        a, b = sorted(int(s) for s in k.split("-"))
        iv[(a, b)] = (Fr(lo), Fr(hi))
    pen = {}
    for k, cs in cert.get("pen", {}).items():
        a, b = sorted(int(s) for s in k.split("-"))
        cs = [Fr(c) for c in cs]
        while cs and cs[-1] == 0:
            cs.pop()
        if cs:
            pen[(a, b)] = cs
    return dict(sizes=[int(s) for s in cert["sizes"]], iv=iv, pen=pen, name=name), dict(bound=Fr(rep["bound"]))


def cap_ok(lo, c, T):
    """lo <= L(c) = c T - sqrt((1 - c^2)(1 - T^2)), the bound of the cap lemma for a pair with inner product <= c <= -T."""
    s = c * T - lo
    return c <= -T and s >= 0 and s * s >= (1 - c * c) * (1 - T * T)


def poly_eq(cs, target):
    target = list(target)
    while target and target[-1] == 0:
        target.pop()
    return list(cs) == target


def separation(cfg):
    ok, d = lp3.check_file(os.path.join(CERTS, f"{cfg['LP']}.json"), verbose=False)
    T = Fr(d["T"])
    need(ok and int(d["N"]) == N and Fr(d["Estar"]) == ESTAR, f"separation: E <= {ESTAR} implies all inner products < T = {T}")
    return T


def six(cfg):
    print("SIX POINTS, E* = 13/2")
    T = separation(cfg)
    # ---------------------------------------------------------------- cell I
    c1, r1 = load(cfg["I"])
    print(f" cell I ({cfg['I']}): no inner product below b")
    b = None
    if c1:
        need(c1["sizes"] == [6], "one class of six points")
        b, hi = c1["iv"][(0, 0)]
        need(hi >= T, f"interval [{b}, {hi}] reaches T")
        cs = c1["pen"].get((0, 0), [])
        c = cs[-1] if cs else Fr(0)
        need(c > 0 and poly_eq(cs, [0, 0, c / 4, c, c]), f"penalty c t^2 (t + 1/2)^2 with c = {c}")
        eps = ESTAR - r1["bound"]
        eta = eps / c
        dl = DELTA_I
        print(f"      verified: E - c sum q >= 13/2 - eps, eps = {float(eps):.4e}; hence sum q <= eta = eps/c = {float(eta):.4e}")
        need(dl < Fr(1, 4) and dl * dl * (Fr(1, 2) - dl) ** 2 > eta,
             f"delta = {dl}: delta^2 (1/2 - delta)^2 = {float(dl * dl * (Fr(1, 2) - dl) ** 2):.4e} > eta, so every inner product is within delta of 0 or of -1/2")
        need(5 / (3 + 2 * dl) + 10 / (2 + 2 * dl) > ESTAR, "at most five inner products near -1/2 would give E > 13/2")
        need(6 + 30 * dl < 7, "|sum x_i|^2 >= 0 allows at most six inner products near -1/2")
        need(graphs6.lemma(dl, verbose=False), "graph lemma: the six pairs near -1/2 form two disjoint triangles (5005 graphs, exact inertia)")
        L = local3.Local("B6", ell=local3.ELL["B6"], verbose=False)
        ok, mu = L.check(TAU_B, verbose=False)
        need(ok and dl <= TAU_B, f"local theorem for B with tau = {TAU_B} >= delta (mu = {float(mu) if mu else None})")
    # ---------------------------------------------------------------- cell III
    c3, r3 = load(cfg["III"])
    print(f" cell III ({cfg['III']}): smallest inner product <= a")
    a = None
    if c3:
        need(c3["sizes"] == [2, 4], "classes: the pair with the smallest inner product, the other four points")
        lo, a = c3["iv"][(0, 0)]
        need(lo == -1, f"pair interval [-1, {a}]")
        plo, phi = c3["iv"][(0, 1)]
        need(phi >= T and (plo <= -1 or cap_ok(plo, a, T)), f"pair-rest interval [{plo}, {phi}] contains [L({a}), T)")
        rlo, rhi = c3["iv"][(1, 1)]
        need(rlo == -1 and rhi >= T, f"rest-rest interval [{rlo}, {rhi}] contains [-1, T)")
        c = c3["pen"].get((0, 0), [Fr(0)])[-1]
        need(c > 0 and poly_eq(c3["pen"].get((0, 0), []), [c, c]) and poly_eq(c3["pen"].get((0, 1), []), [0, 0, c])
             and poly_eq(c3["pen"].get((1, 1), []), [c / 9, 2 * c / 3, c]), f"penalties c (1+t), c t^2, c (t + 1/3)^2 with c = {c}")
        eps = ESTAR - r3["bound"]
        h = eps / c
        print(f"      verified: E - penalty >= 13/2 - eps, eps = {float(eps):.4e}; hence (1 + t_12) + sum t^2 + sum (t + 1/3)^2 <= h = {float(h):.4e}")
        need(h <= 1 and h <= SIGMA_A ** 2, f"h <= sigma_A^2 = {float(SIGMA_A ** 2):.6f}: the sum of the squared deviations from A is at most sigma_A^2")
        L = local3.Local("A6", ell=local3.ELL["A6"], verbose=False)
        ok, mu = L.check_sum(SIGMA_A, verbose=False)
        need(ok, f"local theorem for A under the hypothesis sum of delta_ij^2 <= ({SIGMA_A})^2: Phi - mu I >= 0 with mu = {float(mu) if mu else None}")
    # ---------------------------------------------------------------- cells II
    slabs = []
    for name in cfg["II"].split(","):
        cc, rr = load(name)
        if not cc:
            continue
        lo, hi = cc["iv"][(0, 0)]
        plo, phi = cc["iv"][(0, 1)]
        rlo, rhi = cc["iv"][(1, 1)]
        print(f" cell II ({name}): smallest inner product in [{lo}, {hi}]")
        need(cc["sizes"] == [2, 4] and not cc["pen"], "classes pair/rest, no penalty")
        need(phi >= T and (plo <= lo or cap_ok(plo, hi, T)), f"pair-rest interval [{plo}, {phi}] contains [max(lo, L(hi)), T)")
        need(rlo <= lo and rhi >= T, f"rest-rest interval [{rlo}, {rhi}] contains [lo, T)")
        need(rr["bound"] > ESTAR, f"verified bound 13/2 + {float(rr['bound'] - ESTAR):.4e} > 13/2")
        slabs.append((lo, hi))
    slabs.sort()
    if a is not None and b is not None and slabs:
        ok = slabs[0][0] <= a and slabs[-1][1] >= b and all(slabs[i][1] >= slabs[i + 1][0] for i in range(len(slabs) - 1))
        need(ok, f"cover: [-1, {a}], the slabs {', '.join(f'[{lo}, {hi}]' for lo, hi in slabs)} and [{b}, T) cover [-1, T)")
    else:
        need(False, "cover of [-1, T) by the cells")


if __name__ == "__main__":
    cfg = dict(DEFAULT)
    for arg in sys.argv[1:]:
        k, v = arg.split("=")
        cfg[k] = v
    six(cfg)
    print("RESULT N = 6: " + ("ALL CHECKS PASSED" if not FAIL else f"{len(FAIL)} CHECKS FAILED"))
    for t in FAIL:
        print("   failed:", t)
    sys.exit(1 if FAIL else 0)
