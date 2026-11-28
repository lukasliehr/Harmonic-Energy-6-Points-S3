"""The lemmas `pot<ab>` of the statement module of a cell: the potential minus the penalty of a pair type, written out.

Used by n6cert.py (emit).  Run as a script it inserts the lemmas into the existing statement modules:
    n6pot.py Certificates/Cells LABEL...
"""
import re, sys, os


def pot_text(pens, D, sP):
    """pens: {(a, b): (ps, ns)} with the lists of the positive and negative parts of the digits."""
    out = ""
    for (a, b), (ps, ns) in sorted(pens.items()):
        n = max(len(ps), len(ns))
        co = [(ps[j] if j < len(ps) else 0) - (ns[j] if j < len(ns) else 0) for j in range(n)]
        terms = []
        for j, c in enumerate(co):
            if c == 0:
                continue
            mono = "" if j == 0 else (" * t" if j == 1 else f" * t ^ {j}")
            terms.append((c, mono))
        if terms:
            poly = ""
            for k, (c, mono) in enumerate(terms):
                lit = f"{abs(c)}{mono}"
                poly += (("-" if c < 0 else "") + lit) if k == 0 else ((" - " if c < 0 else " + ") + lit)
            rhs = f"1 / (2 - 2 * t) - ({poly}) / 2 ^ {sP}"
            doc = (f"/-- The potential minus the penalty of the pair type `({a}, {b})`: the penalty is the polynomial with the digits\n"
                   f"`qps{a}{b}` at the scale `2 ^ {sP}`. -/\n")
        else:
            rhs = "1 / (2 - 2 * t)"
            doc = f"/-- The pair type `({a}, {b})` has no penalty. -/\n"
        out += (doc +
                f"theorem pot{a}{b} (t : ℝ) : CAP.Wsos.penPot params sP qp {a} {b} t = {rhs} := by\n"
                f"  unfold CAP.Wsos.penPot\n"
                f"  rw [CAP.Wsos.digsOk_sound qdig{a}{b} t, show params.D = {D} from rfl, show sP = {sP} from rfl]\n"
                + (f"  simp [Finset.sum_range_succ, qps{a}{b}, qns{a}{b}]\n  try ring\n" if terms
                   else f"  simp [qps{a}{b}, qns{a}{b}]\n") + "\n")
    return out


def parse_list(s):
    s = s.strip()
    assert s[0] == "[" and s[-1] == "]"
    out = []
    for x in s[1:-1].split(","):
        x = x.strip()
        if not x:
            continue
        m = re.match(r'hex% "([0-9a-f]+)"', x)
        out.append(int(m.group(1), 16) if m else int(x))
    return out


def main():
    root = sys.argv[1]
    for label in sys.argv[2:]:
        dtxt = open(os.path.join(root, f"C{label}D.lean")).read()
        pens = {}
        for m in re.finditer(r"noncomputable def qps(\d)(\d) : List Nat := (\[.*?\])\n", dtxt):
            a, b = int(m.group(1)), int(m.group(2))
            ns = re.search(rf"noncomputable def qns{a}{b} : List Nat := (\[.*?\])\n", dtxt).group(1)
            pens[a, b] = (parse_list(m.group(3)), parse_list(ns))
        par = re.search(r"noncomputable def params : CAP.Wsos.Params :=\n  ⟨([0-9, ]+)⟩", dtxt).group(1).split(",")
        D = int(par[4])
        sP = int(re.search(r"noncomputable def sP : Nat := (\d+)", dtxt).group(1))
        spath = os.path.join(root, f"C{label}S.lean")
        stxt = open(spath).read()
        marker = f"/-- info: 'N6Cert.C{label}.bound' depends on axioms"
        if "theorem pot" in stxt:
            a0 = stxt.index("/-- The potential minus the penalty") if "/-- The potential minus the penalty" in stxt else stxt.index("/-- The pair type")
            stxt = stxt[:a0] + stxt[stxt.index(marker):]
        stxt = stxt.replace(marker, pot_text(pens, D, sP) + marker)
        open(spath, "w").write(stxt)
        print(label, "pair types", sorted(pens), "D", D, "sP", sP)


if __name__ == "__main__":
    main()
