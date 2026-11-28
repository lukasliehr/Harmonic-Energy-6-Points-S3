module

public import CAP.Wsos.Excl
public import CAP.Wsos.Energy

/-!
# The theorem of a typed certificate with rooted sums over the points other than the root

`bound_claimX`: let the data of a typed certificate with a phantom class satisfy `CertHoldsX`, let the checks of
the domain (`domOk`), of a claim (`claimOk`) and of the bound (`boundXOk`) be accepted, and let functions
`φ a b : ℝ → ℝ` satisfy `H (a, b) (t) ≤ 2 ^ sP * φ a b t` on the intervals of the domain (`MinorantX`). Then
every configuration `x` of the claim satisfies

  `tp / tq < ∑ i < j, φ (cls i) (cls j) (x i · x j)`,

where the two classes are taken in increasing order.

`minorantX_of_signs`: the check `signsXOk` gives `MinorantX` for the potential with a penalty,
`φ a b t = 1 / (2 - 2 t) - Q a b (t) / 2 ^ sP` (`penPot`), where `Q a b` is the polynomial with the signed
digits of the number `Qp a b`.
-/

@[expose] public section

namespace CAP.Wsos

open Finset CAP.ThreePoint

/-! ## The pair polynomials and the potential -/

/-- The pair polynomial of every pair type that occurs is at most `2 ^ sP` times the function `φ a b` at the
inner products of its interval. -/
def MinorantX (P : Params) (C : Cert) (Dm : Dom) (sP : ℕ) (φ : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ a < P.q, ∀ b < P.q, a ≤ b → 0 < pcnt C a b → ∀ t : ℝ, (Dm.iv a b).lo ≤ t → t ≤ (Dm.iv a b).hi → t < 1 →
    spolyV P.wP (1 : ℝ) t P.D (C.H a b) ≤ 2 ^ sP * φ a b t

/-- The potential `1 / (2 - 2 t)` minus the penalty of the pair type `(a, b)`: the polynomial with the signed
digits of `Qp a b`, at the scale `2 ^ sP`. -/
noncomputable def penPot (P : Params) (sP : ℕ) (Qp : ℕ → ℕ → ℕ) (a b : ℕ) (t : ℝ) : ℝ :=
  1 / (2 - 2 * t) - spolyV P.wP (1 : ℝ) t P.D (Qp a b) / 2 ^ sP

theorem digAdd_sound {P : Params} {H Q Hq : ℕ} (h : digAdd P H Q Hq = true) (E t : ℝ) :
    spolyV P.wP E t P.D Hq = spolyV P.wP E t P.D H + spolyV P.wP E t P.D Q := by
  unfold spolyV
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hd : slot P.wP Hq i + 1 <<< (P.wP - 1) = slot P.wP H i + slot P.wP Q i :=
    Nat.eq_of_beq_eq_true ((allN_iff _ _).mp h i (mem_range.mp hi))
  rw [Nat.one_shiftLeft] at hd
  have hd' : (slot P.wP Hq i : ℤ) + 2 ^ (P.wP - 1) = slot P.wP H i + slot P.wP Q i := by exact_mod_cast hd
  have e : sdig P.wP Hq i = sdig P.wP H i + sdig P.wP Q i := by
    unfold sdig
    linarith
  rw [e]
  push_cast
  ring

/-- The polynomial whose signed digits are given by two lists. -/
theorem digsOk_sound {w c n : ℕ} {ps ns : List ℕ} (h : digsOk w c ps ns n = true) (t : ℝ) :
    spolyV w (1 : ℝ) t n c = ∑ j ∈ range (n + 1), (((ps.getD j 0 : ℕ) : ℝ) - ((ns.getD j 0 : ℕ) : ℝ)) * t ^ j := by
  unfold spolyV
  refine sum_congr rfl fun j hj => ?_
  have hd : slot w c j + nth ns j = nth ps j + 1 <<< (w - 1) :=
    Nat.eq_of_beq_eq_true ((allN_iff _ _).mp h j (mem_range.mp hj))
  rw [Nat.one_shiftLeft, nth_eq, nth_eq] at hd
  have hd' : (slot w c j : ℤ) + ns.getD j 0 = ps.getD j 0 + 2 ^ (w - 1) := by exact_mod_cast hd
  have e : sdig w c j = (ps.getD j 0 : ℤ) - ns.getD j 0 := by
    unfold sdig
    linarith
  rw [e]
  unfold hpow
  push_cast
  ring

/-- **The sign conditions with penalties.** -/
theorem minorantX_of_signs {P : Params} {C : Cert} {Dm : Dom} {sP : ℕ} {Hq Qp : ℕ → ℕ → ℕ} {sg : ℕ → ℕ → Sign}
    (h : signsXOk P C Dm sP Hq Qp sg = true) : MinorantX P C Dm sP (penPot P sP Qp) := by
  intro a ha b hb hab hp t h1 h2 ht1
  have h' : (Nat.blt b a || Nat.beq (pcnt C a b) 0
      || (signOk P sP (Hq a b) (Dm.iv a b) (sg a b) && digAdd P (C.H a b) (Qp a b) (Hq a b))) = true :=
    (all2N_iff _ _).mp h a ha b hb
  rw [Bool.or_eq_true, Bool.or_eq_true] at h'
  rcases h' with (h' | h') | h'
  · rw [Nat.blt_eq] at h'
    omega
  · exact absurd (Nat.eq_of_beq_eq_true h') hp.ne'
  · rw [Bool.and_eq_true] at h'
    have hs := signOk_sound h'.1 t h1 h2
    have hd := digAdd_sound h'.2 1 t
    have hpos : (0 : ℝ) < 2 - 2 * t := by linarith
    have h2p : (0 : ℝ) < 2 ^ sP := by positivity
    have hq : spolyV P.wP (1 : ℝ) t P.D (Hq a b) ≤ 2 ^ sP / (2 - 2 * t) := by
      rw [le_div_iff₀ hpos]
      linarith
    have e : (2 : ℝ) ^ sP * penPot P sP Qp a b t
        = 2 ^ sP / (2 - 2 * t) - spolyV P.wP (1 : ℝ) t P.D (Qp a b) := by
      unfold penPot
      field_simp
    rw [e]
    linarith

section Points

variable {P : Params} {C : Cert} {ph : ℕ} {xs : List TyX} {Dm : Dom} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {cls : ι → ℕ} {x : ι → EuclideanSpace ℝ (Fin 4)}

/-- **The domain of the checker contains the domain of the source** (as `inDomain_of_source`). -/
theorem inDomain_of_sourceX (H : CertHoldsX P C ph xs) (hdom : domOk P C Dm xs = true)
    (hS : InSource P.q C Dm cls x) : InDomain P C xs cls x := by
  have L := hS.lab
  have hbox : ∀ i j : ι, i ≠ j → cls i ≤ cls j → IvHolds (Dm.iv (cls i) (cls j)) (inner ℝ (x i) (x j)) :=
    fun i j hij hle => ⟨(boxIn_pos (pair_boxIn hdom L hij hle)).1, (boxIn_pos (pair_boxIn hdom L hij hle)).2,
      (hS.iv i j hij hle).1, (hS.iv i j hij hle).2⟩
  refine ⟨L, hS.unit, ?_, ?_⟩
  · intro i j hij hle
    exact boxIn_sound (pair_boxIn hdom L hij hle) (hS.iv i j hij hle).1 (hS.iv i j hij hle).2
  · intro i j k hd hij hjk w hw g hg
    have m1 : 0 < mult C (cls i) (cls j) (cls k) := L.mult_pos hd
    have m2 : 0 < mult C (cls i) (cls k) (cls j) := L.mult_pos ⟨hd.2.1, hd.1, hd.2.2.symm⟩
    have m3 : 0 < mult C (cls j) (cls k) (cls i) := L.mult_pos ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
    obtain ⟨hmem, ea, eb, ec⟩ :=
      findX_spec _ _ _ xs (H.cover _ (L.lt i) _ (L.lt j) _ (L.lt k) hij hjk m3 m2 m1)
    have hdom' := hdom
    unfold domOk at hdom'
    rw [Bool.and_eq_true, Bool.and_eq_true] at hdom'
    have hw' : weightsIn (domGens Dm (findX (cls i) (cls j) (cls k) xs).a (findX (cls i) (cls j) (cls k) xs).b
        (findX (cls i) (cls j) (cls k) xs).c) (findX (cls i) (cls j) (cls k) xs).weights = true :=
      (allX_iff _ xs).mp hdom'.1.2 _ hmem
    rw [ea, eb, ec] at hw'
    have hgm : g ∈ domGens Dm (cls i) (cls j) (cls k) := gensIn_mem (weightsIn_mem hw' w hw) g hg
    have hcut : ∀ g ∈ findCuts (cls i) (cls j) (cls k) Dm.cuts, termsOk g.deg g.terms = true
        ∧ 0 ≤ gval g (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)) := by
      intro g' hg'
      obtain ⟨Y, hY, hgY⟩ := findCuts_mem hg'
      exact ⟨gensOk_mem (cutsOk_mem hdom'.2 Y hY) g' hgY, hS.cuts i j k hd hij hjk g' hg'⟩
    exact domGens_nonneg P.m Dm (cls i) (cls j) (cls k) (x i) (x j) (x k) (hS.unit i) (hS.unit j) (hS.unit k)
      (hbox i j hd.1 hij) (hbox i k hd.2.1 (le_trans hij hjk)) (hbox j k hd.2.2 hjk) hcut hgm

/-- **The sum of the constants exceeds `tp / tq`.** `Ener` is any number for which the typed bound gives the
inequality `hE`. -/
theorem boundXOk_sound {sP M tp tq : ℕ} (h : boundXOk P C xs sP M tp tq = true) (L : Labelling P.q C cls)
    (Ener : ℝ)
    (hE : dsum3 (fun i j k => tyC P C (typeOf xs (cls i) (cls j) (cls k)))
      ≤ 6 * (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * Ener) :
    (tp : ℝ) / tq < Ener := by
  unfold boundXOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hM, htq⟩, hdiv⟩, hlt⟩ := h
  have hc := consts_eq (P := P) (xs := xs) L hM hdiv
  rw [shl_one] at hlt
  have hlt' : bF P M * 2 ^ (P.m * P.D + P.aP + sP) * tp + tq * sum3N (cTerm C xs M fun X => X.c2n) P.q
      < tq * sum3N (cTerm C xs M fun X => X.c2p) P.q := hlt
  rw [bF_eq] at hlt'
  have hltR : (6 * (P.d.factorial : ℝ) * M) * 2 ^ (P.m * P.D + P.aP + sP) * tp
        + tq * (sum3N (cTerm C xs M fun X => X.c2n) P.q : ℝ)
      < tq * (sum3N (cTerm C xs M fun X => X.c2p) P.q : ℝ) := by
    exact_mod_cast hlt'
  have htqR : (0 : ℝ) < tq := Nat.cast_pos.mpr htq
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfR : (0 : ℝ) < (P.d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 := mul_le_mul_of_nonneg_left hE (mul_pos hfR hMR).le
  rw [hc] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 htqR.le
  rw [div_lt_iff₀ htqR]
  have hpos : (0 : ℝ) < 6 * (P.d.factorial : ℝ) * M * 2 ^ (P.m * P.D + P.aP + sP) := by positivity
  refine lt_of_mul_lt_mul_left ?_ hpos.le
  linarith

end Points

/-- **The bound of a certificate for a claim.** -/
theorem bound_claimX {P : Params} {C : Cert} {xs : List TyX} {Dm : Dom} {Cl : Claim} {ph sP M tp tq n : ℕ}
    {cls : Fin n → ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 4)} {φ : ℕ → ℕ → ℝ → ℝ} (H : CertHoldsX P C ph xs)
    (hdom : domOk P C Dm xs = true) (hmin : MinorantX P C Dm sP φ) (hb : boundXOk P C xs sP M tp tq = true)
    (hcl : claimOk P C Dm Cl = true) (hC : InClaim P.q C Cl.K cls x) :
    (tp : ℝ) / tq < ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      φ (min (cls i) (cls j)) (max (cls i) (cls j)) (inner ℝ (x i) (x j)) := by
  have hS := inSource_of_claim hcl hC
  have hD := inDomain_of_sourceX H hdom hS
  have hT := typed_boundX H hD
  have L := hS.lab
  have key : ∀ i j : Fin n, i ≠ j → cls i ≤ cls j →
      pairH P C (cls i) (cls j) (wv P.m x i j)
        ≤ (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * φ (cls i) (cls j) (inner ℝ (x i) (x j)) := by
    intro i j hij hle
    obtain ⟨hlo, hhi⟩ := hS.iv i j hij hle
    have ht1 : inner ℝ (x i) (x j) < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one (hS.unit i) (hS.unit j)).mpr fun e => hij (hS.inj e)
    have hH := hmin _ (L.lt i) _ (L.lt j) hle (L.pcnt_pos hij) _ hlo hhi ht1
    have h3 : (2 : ℝ) ^ P.aP * (((2 : ℝ) ^ P.m) ^ P.D * spolyV P.wP (1 : ℝ) (inner ℝ (x i) (x j)) P.D (C.H (cls i) (cls j)))
        ≤ (2 : ℝ) ^ P.aP * (((2 : ℝ) ^ P.m) ^ P.D * (2 ^ sP * φ (cls i) (cls j) (inner ℝ (x i) (x j)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by positivity)) (by positivity)
    have e : (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * φ (cls i) (cls j) (inner ℝ (x i) (x j))
        = (2 : ℝ) ^ P.aP * (((2 : ℝ) ^ P.m) ^ P.D * (2 ^ sP * φ (cls i) (cls j) (inner ℝ (x i) (x j)))) := by
      rw [pow_add, pow_add, pow_mul]
      ring
    unfold pairH wv
    rw [spolyV_hom, e]
    exact h3
  set g : Fin n → Fin n → ℝ := fun i j => φ (min (cls i) (cls j)) (max (cls i) (cls j)) (inner ℝ (x i) (x j))
    with hg
  have hsymm : ∀ i j, g i j = g j i := by
    intro i j
    rw [hg]
    simp only
    rw [min_comm, max_comm, real_inner_comm]
  have key2 : ∀ i j : Fin n, i ≠ j →
      pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv P.m x i j)
        ≤ (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * g i j := by
    intro i j hij
    rcases le_total (cls i) (cls j) with hle | hle
    · rw [hg]
      simp only
      rw [min_eq_left hle, max_eq_right hle]
      exact key i j hij hle
    · have h := key j i (Ne.symm hij) hle
      rw [wv_comm P.m x i j] at h
      have e1 : min (cls i) (cls j) = cls j := min_eq_right hle
      have e2 : max (cls i) (cls j) = cls i := max_eq_left hle
      rw [hsymm i j, hg]
      simp only
      rw [e1, e2, min_eq_left hle, max_eq_right hle]
      exact h
  have hsum : (∑ i, ∑ j, if i ≠ j then
        pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv P.m x i j) else 0)
      ≤ (2 : ℝ) ^ (P.m * P.D + P.aP + sP) * ∑ i, ∑ j, if i ≠ j then g i j else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_pos hij, if_pos hij]
      exact key2 i j hij
  rw [sum_ne_eq_two_mul_sum_lt g hsymm] at hsum
  refine boundXOk_sound hb L _ ?_
  have hT' : dsum3 (fun i j k => tyC P C (typeOf xs (cls i) (cls j) (cls k)))
      ≤ 3 * (∑ i, ∑ j, if i ≠ j then
          pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv P.m x i j) else 0) := hT
  linarith

end CAP.Wsos
