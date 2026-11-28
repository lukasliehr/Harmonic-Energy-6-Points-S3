module

public import CAP.Wsos.CertKernel

/-!
# The typed three-point bound with rooted sums over the points other than the root: the checks (`Init` only)

In the schema of `CAP/Wsos/TypedBound.lean` the rooted forms of a root are summed over all pairs of points, the
root included. In the schema of this file they are summed over the pairs of points other than the root. The data
are those of a typed certificate (`CAP.Wsos.Cert`) with one further class `ph` without points, the *phantom*
class: in the share equation of a pair type the rows of the root are the rows of the class `ph`, and the
Gram matrices of degree `0` vanish on these rows (`phOk`). Hence the rooted forms at pairs (root, point) do not
occur in the share equation, and it reads

  `∑ classes c, mult c * share (a, b → c) = H (a, b) - ρ (a; b) - ρ (b; a)`,

where `ρ (a; b)` is the rooted form of a root of the class `a` at two coinciding points of the class `b`.

* `shareOfX`, `tyOfX`: the shares and the record of a triple type for the checker, as `shareOf`, `tyOf` with the
  phantom class.
* `phOk`: the blocks `(ph, b)` of the Gram matrices of degree `0` of all classes are zero.
* `boundXOk`: the sum of the constants over the triples of points exceeds `tp / tq` in the unit of the energy.
* `signsXOk`: for every pair type, a sign condition (`signOk`) for a polynomial `Hq`, and `Hq = H + Q` digit by
  digit (`digAdd`): the pair polynomial `H` is at most `2 ^ sP * (1 / (2 - 2 t)) - Q (t)`; `Q` is a penalty.
-/

@[expose] public section

namespace CAP.Wsos

/-- The share of the pair type `(a, b)` for the third class `c`, with the phantom class `ph` in the rooted
blocks of the share equation. -/
noncomputable def shareOfX (C : Cert) (ph a b c : Nat) : Share :=
  cond (Nat.beq c (C.last a b))
    ⟨mult C a b c, C.H a b, tab (C.p a b) c, tab (mult C a b) c, [⟨C.gram a, ph, b⟩, ⟨C.gram b, ph, a⟩]⟩
    ⟨1, C.p a b c, [], [], []⟩

/-- The record of the triple type for the checker. -/
noncomputable def tyOfX (C : Cert) (ph : Nat) (X : TyX) : Ty :=
  ⟨C.box X.a X.b, C.box X.a X.c, C.box X.b X.c, shareOfX C ph X.a X.b X.c, shareOfX C ph X.a X.c X.b,
    shareOfX C ph X.b X.c X.a, ⟨C.gram X.a, X.b, X.c⟩, ⟨C.gram X.b, X.a, X.c⟩, ⟨C.gram X.c, X.a, X.b⟩,
    X.weights, X.c2p, X.c2n, X.Np, X.Nn⟩

/-- All entries of the block `(ph, b)` of the Gram matrix `G` of degree `0` are zero. -/
noncomputable def zeroBlock (P : Params) (G ph b : Nat) : Bool :=
  (fun N => (fun Gr =>
      allN (fun j => allN (fun i =>
        Nat.beq (slot P.wG Gr (Nat.add (Nat.mul N j) i)) (Nat.shiftLeft 1 (Nat.pred P.wG))) (Nat.succ P.d))
        (Nat.succ P.d))
      (Nat.shiftRight G (Nat.mul P.wG (Nat.add (Nat.mul ph (Nat.succ P.d)) (Nat.mul N (Nat.mul b (Nat.succ P.d)))))))
    (Nat.mul P.q (Nat.succ P.d))

/-- The rows of the phantom class in the Gram matrices of degree `0` of all classes are zero. -/
noncomputable def phOk (P : Params) (C : Cert) (ph : Nat) : Bool :=
  all2N (fun a b => zeroBlock P (hd (C.gram a)) ph b) P.q

/-- The sum of the constants over the triples of points exceeds `tp / tq`:
`6 d! M 2 ^ (m D + aP + sP) tp + tq Sn < tq Sp`, where `Sp - Sn = ∑ cnt c2 (M / μ)`. -/
noncomputable def boundXOk (P : Params) (C : Cert) (xs : List TyX) (sP M tp tq : Nat) : Bool :=
  Nat.ble 1 M && Nat.ble 1 tq && all3N (divOk C xs M) P.q
    && Nat.blt
      (Nat.add (Nat.mul (Nat.mul (bF P M) (Nat.shiftLeft 1 (Nat.add (Nat.add (Nat.mul P.m P.D) P.aP) sP))) tp)
        (Nat.mul tq (sum3N (cTerm C xs M fun X => X.c2n) P.q)))
      (Nat.mul tq (sum3N (cTerm C xs M fun X => X.c2p) P.q))

/-- The digits of `Hq` are the sums of the digits of `H` and of `Q`. -/
noncomputable def digAdd (P : Params) (H Q Hq : Nat) : Bool :=
  allN (fun j => Nat.beq (Nat.add (slot P.wP Hq j) (Nat.shiftLeft 1 (Nat.pred P.wP)))
    (Nat.add (slot P.wP H j) (slot P.wP Q j))) (Nat.succ P.D)

/-- The signed digits `0, …, n` of `c` are the differences of the entries of the lists `ps` and `ns`
(`0` after the end of a list). -/
noncomputable def digsOk (w c : Nat) (ps ns : List Nat) (n : Nat) : Bool :=
  allN (fun j => Nat.beq (Nat.add (slot w c j) (nth ns j)) (Nat.add (nth ps j) (Nat.shiftLeft 1 (Nat.pred w))))
    (Nat.succ n)

/-- The sign conditions with penalties of all pair types that occur. -/
noncomputable def signsXOk (P : Params) (C : Cert) (Dm : Dom) (sP : Nat) (Hq Qp : Nat → Nat → Nat)
    (sg : Nat → Nat → Sign) : Bool :=
  all2N (fun a b => Nat.blt b a || Nat.beq (pcnt C a b) 0
    || (signOk P sP (Hq a b) (Dm.iv a b) (sg a b) && digAdd P (C.H a b) (Qp a b) (Hq a b))) P.q

end CAP.Wsos
