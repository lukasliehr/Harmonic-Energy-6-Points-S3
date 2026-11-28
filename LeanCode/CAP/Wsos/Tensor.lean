module

public import CAP.Wsos.Sound
public import CAP.Wsos.TensorKernel
public import CAP.Subdivision.PairSound

/-!
# The inequality of a triple type by subdivision: soundness

`tyHolds_of_pair`: let the tests `hOk` (for the residual of the triple type
`T`) and `gOk` (for a generator `g` of a weight of `T`) be accepted with the arrays `xh`, `xg`, and let the
statement `CAP.BernPair.Good` hold for these arrays, which the accepted trees give. Then `TyHolds P T`: at every
point of the cube at which the generators of the weights of `T` are nonnegative, the left-hand side of the
identity of the triple type is at least its constant. This is the hypothesis `ty` of the theorem of the schema
(`CAP.Wsos.typed_bound`), which `CAP.Wsos.checkTy` proves by sums of squares.

The proof: the number of the residual stands for the polynomial `RP = lamV - c - WP` (as in `checkTy_sound`),
whose coefficients are bounded; in the layout of the tensor product the number with the bias added is the array
of the coefficients of `RP` (`array_of_rep`), so the polynomial of `CAP.Bernstein.pEval` is `RP`
(`pEval_of_rep`). The same holds for the generator. `CAP.BernPair.pair_sound` gives `RP ≥ 0` where `g ≥ 0`.
-/

@[expose] public section

namespace CAP.Wsos

open Finset MvPolynomial CAP

/-! ## Exponents in the cube -/

/-- The exponent `(e1, e2, e3)`. -/
noncomputable def mk3 (e1 e2 e3 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e1 + Finsupp.single 1 e2 + Finsupp.single 2 e3

theorem mk3_apply (e1 e2 e3 : ℕ) : mk3 e1 e2 e3 0 = e1 ∧ mk3 e1 e2 e3 1 = e2 ∧ mk3 e1 e2 e3 2 = e3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mk3]

theorem mk3_eta (m : Fin 3 →₀ ℕ) : mk3 (m 0) (m 1) (m 2) = m := by
  ext i
  fin_cases i <;> simp [mk3]

/-- A sum over the support of a polynomial of total degree at most `n` is a sum over the cube of exponents. -/
theorem sum_support_cube {A : Type*} [CommRing A] (F : Poly) (n : ℕ) (hdeg : F.totalDegree ≤ n)
    (H : (Fin 3 →₀ ℕ) → A) :
    ∑ m ∈ F.support, ((coeff m F : ℤ) : A) * H m
      = ∑ e3 ∈ range (n + 1), ∑ e2 ∈ range (n + 1), ∑ e1 ∈ range (n + 1),
          ((coeff (mk3 e1 e2 e3) F : ℤ) : A) * H (mk3 e1 e2 e3) := by
  classical
  have hsub : F.support ⊆ ((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).image
      (fun p : ℕ × ℕ × ℕ => mk3 p.2.2 p.2.1 p.1) := by
    intro m hm
    have hd := degree_le hdeg hm
    rw [mem_image]
    refine ⟨(m 2, m 1, m 0), ?_, mk3_eta m⟩
    simp only [mem_product, mem_range]
    omega
  rw [sum_subset hsub (fun m _ hm => by rw [notMem_support_iff.mp hm]; simp), sum_image]
  · rw [sum_product]
    refine sum_congr rfl fun e3 _ => ?_
    rw [sum_product]
  · intro p _ p' _ h
    have h0 := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 3 →₀ ℕ => m 1) h
    have h2 := congrArg (fun m : Fin 3 →₀ ℕ => m 2) h
    simp only [(mk3_apply _ _ _).1, (mk3_apply _ _ _).2.1, (mk3_apply _ _ _).2.2] at h0 h1 h2
    exact Prod.ext h2 (Prod.ext h1 h0)

theorem digits3 (m e1 e2 e3 : ℕ) (h1 : e1 < m) (h2 : e2 < m) :
    (e1 + m * (e2 + m * e3)) % m = e1 ∧ (e1 + m * (e2 + m * e3)) / m % m = e2
      ∧ (e1 + m * (e2 + m * e3)) / m / m = e3 := by
  have hm : 0 < m := by omega
  have a1 : (e1 + m * (e2 + m * e3)) % m = e1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have a2 : (e1 + m * (e2 + m * e3)) / m = e2 + m * e3 := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h1, zero_add]
  refine ⟨a1, ?_, ?_⟩
  · rw [a2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · rw [a2, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h2, zero_add]

/-! ## The layout of the tensor product -/

/-- The layout of the tensor product for the degree `n`. -/
structure Tensor (P : Params) (n : ℕ) : Prop where
  k1 : P.k1 = n + 1
  k2 : P.k2 = (n + 1) * (n + 1)
  slots : P.slots = (n + 1) * (n + 1) * (n + 1)
  deg : P.D ≤ n

theorem tensor_of {P : Params} {n : ℕ} (h : tensorOk P n = true) : Tensor P n := by
  unfold tensorOk at h
  simp only [Bool.and_eq_true, nat_beq_iff, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem pos_mk3 {P : Params} {n : ℕ} (hT : Tensor P n) (e1 e2 e3 : ℕ) :
    pos P (mk3 e1 e2 e3) = e1 + (n + 1) * (e2 + (n + 1) * e3) := by
  unfold pos
  rw [(mk3_apply e1 e2 e3).1, (mk3_apply e1 e2 e3).2.1, (mk3_apply e1 e2 e3).2.2, hT.k1, hT.k2]
  ring

/-- The layout of the tensor product is injective. -/
theorem layoutInj_tensor {P : Params} {n : ℕ} (hT : Tensor P n) : LayoutInj P.D P.k1 P.k2 := by
  intro a b c a' b' c' h h' he
  rw [hT.k1, hT.k2] at he
  have hD := hT.deg
  have e : a + (n + 1) * (b + (n + 1) * c) = a' + (n + 1) * (b' + (n + 1) * c') := by
    have e1 : a + (n + 1) * (b + (n + 1) * c) = a + (n + 1) * b + (n + 1) * (n + 1) * c := by ring
    have e2 : a' + (n + 1) * (b' + (n + 1) * c') = a' + (n + 1) * b' + (n + 1) * (n + 1) * c' := by ring
    rw [e1, e2]
    exact he
  obtain ⟨d1, d2, d3⟩ := digits3 (n + 1) a b c (by omega) (by omega)
  obtain ⟨d1', d2', d3'⟩ := digits3 (n + 1) a' b' c' (by omega) (by omega)
  rw [e] at d1 d2 d3
  exact ⟨d1.symm.trans d1', d2.symm.trans d2', d3.symm.trans d3'⟩

/-- **The number of a polynomial as an array.** In the layout of the tensor product, the number of a polynomial
with bounded coefficients, with the bias added to every slot and reduced modulo `2 ^ M`, is the packed array of
its coefficients plus the bias. -/
theorem array_of_rep {P : Params} {n aH : ℕ} (hT : Tensor P n) (hW : 1 ≤ P.W) (h1 : 1 ≤ aH) (haH : aH ≤ P.W)
    {F : Poly} {B r : ℕ} (hB : Bd F B P.D) (hlt : B < 2 ^ (aH - 1)) (hr : Rep P r F) (pM : ℕ)
    (hpM : pM = 2 ^ (P.W * P.slots)) :
    ∃ g : ℕ → ℕ, biased P aH pM r = packSum P.W ((n + 1) * (n + 1) * (n + 1)) g ∧ (∀ e, g e < 2 ^ P.W) ∧
      ∀ e1 e2 e3, e1 < n + 1 → e2 < n + 1 →
        ((g (e1 + (n + 1) * (e2 + (n + 1) * e3)) : ℕ) : ℤ) - 2 ^ (aH - 1) = coeff (mk3 e1 e2 e3) F := by
  set c : ℕ → ℤ := fun e => coeff (mk3 (e % (n + 1)) (e / (n + 1) % (n + 1)) (e / (n + 1) / (n + 1))) F with hc
  have hcB : ∀ e, |c e| ≤ (B : ℤ) := fun e => hB.coeff_le _
  have hB' : (B : ℤ) < 2 ^ (aH - 1) := by exact_mod_cast hlt
  have h2 : (2 : ℤ) ^ aH = 2 * 2 ^ (aH - 1) := by
    have := two_pow_pred h1
    exact_mod_cast this
  have hg : ∀ e, (((c e + 2 ^ (aH - 1)).toNat : ℕ) : ℤ) = c e + 2 ^ (aH - 1) := fun e =>
    Int.toNat_of_nonneg (by have := abs_le.mp (hcB e); linarith)
  have hgl : ∀ e, (c e + 2 ^ (aH - 1)).toNat < 2 ^ P.W := by
    intro e
    have a1 : (((c e + 2 ^ (aH - 1)).toNat : ℕ) : ℤ) < 2 ^ aH := by
      rw [hg e, h2]
      have := abs_le.mp (hcB e)
      linarith
    have a2 : (c e + 2 ^ (aH - 1)).toNat < 2 ^ aH := by exact_mod_cast a1
    exact lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by norm_num) haH)
  refine ⟨fun e => (c e + 2 ^ (aH - 1)).toNat, ?_, hgl, ?_⟩
  · -- the integer of the packed array
    have hdeg : F.totalDegree ≤ n := hB.totalDegree_le.trans hT.deg
    have hev : ev P F = ∑ e ∈ range ((n + 1) * (n + 1) * (n + 1)), c e * 2 ^ (P.W * e) := by
      rw [ev_eq, CAP.Bernstein.sum_cube (n + 1)]
      have := sum_support_cube (A := ℤ) F n hdeg (fun m => 2 ^ (P.W * pos P m))
      simp only [Int.cast_id] at this
      rw [this]
      refine sum_congr rfl fun e3 _ => sum_congr rfl fun e2 h2' => sum_congr rfl fun e1 h1' => ?_
      obtain ⟨d1, d2, d3⟩ := digits3 (n + 1) e1 e2 e3 (mem_range.mp h1') (mem_range.mp h2')
      rw [pos_mk3 hT, hc]
      simp only [d1, d2, d3]
    have hsum : ((packSum P.W ((n + 1) * (n + 1) * (n + 1)) (fun e => (c e + 2 ^ (aH - 1)).toNat) : ℕ) : ℤ)
        = ev P F + ((2 ^ (aH - 1) * ones P.W ((n + 1) * (n + 1) * (n + 1)) : ℕ) : ℤ) := by
      rw [hev, ones_eq P.W _ hW]
      unfold packSum
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [hg e]
      ring
    have hmod : (((r + 2 ^ (aH - 1) * ones P.W ((n + 1) * (n + 1) * (n + 1)) : ℕ) : ℤ))
        ≡ ((packSum P.W ((n + 1) * (n + 1) * (n + 1)) (fun e => (c e + 2 ^ (aH - 1)).toNat) : ℕ) : ℤ)
          [ZMOD (((2 ^ (P.W * ((n + 1) * (n + 1) * (n + 1))) : ℕ) : ℕ) : ℤ)] := by
      rw [hsum]
      have hr' : (r : ℤ) ≡ ev P F [ZMOD (2 : ℤ) ^ (P.W * ((n + 1) * (n + 1) * (n + 1)))] := by
        have := hr
        unfold Rep Mb at this
        rwa [hT.slots] at this
      push_cast
      exact hr'.add_right _
    have hnat := (Int.natCast_modEq_iff.mp hmod)
    have hlt2 := packSum_lt P.W ((n + 1) * (n + 1) * (n + 1)) (fun e => (c e + 2 ^ (aH - 1)).toNat)
      (fun e _ => hgl e)
    show (r + (1 <<< (aH - 1)) * ones P.W P.slots) &&& (pM - 1) = _
    rw [hpM, Nat.and_two_pow_sub_one_eq_mod, Nat.one_shiftLeft, hT.slots]
    exact Eq.trans hnat (Nat.mod_eq_of_lt hlt2)
  · intro e1 e2 e3 he1 he2
    obtain ⟨d1, d2, d3⟩ := digits3 (n + 1) e1 e2 e3 he1 he2
    show (((c (e1 + (n + 1) * (e2 + (n + 1) * e3)) + 2 ^ (aH - 1)).toNat : ℕ) : ℤ) - 2 ^ (aH - 1) = _
    rw [hg, hc]
    simp only [d1, d2, d3]
    ring

/-- The value of a polynomial at a real point as a sum over its support. -/
theorem rv_eq (x y z : ℝ) (F : Poly) :
    rv x y z F = ∑ m ∈ F.support, ((coeff m F : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1 * z ^ m 2) := by
  unfold rv
  rw [coe_eval₂Hom, eval₂_eq']
  refine sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_three]
  simp

/-- **The polynomial of the array.** In the layout of the tensor product, the polynomial that
`CAP.Bernstein.pEval` reads from the biased number of a polynomial with bounded coefficients is this polynomial. -/
theorem pEval_of_rep {P : Params} {Q : CAP.Bernstein.Params} (hT : Tensor P Q.n) (hW : 1 ≤ P.W) (hV : Q.V = P.W)
    (h1 : 1 ≤ Q.aH) (haH : Q.aH ≤ P.W) {F : Poly} {B r : ℕ} (hB : Bd F B P.D) (hlt : B < 2 ^ (Q.aH - 1))
    (hr : Rep P r F) (pM : ℕ) (hpM : pM = 2 ^ (P.W * P.slots)) (x y z : ℝ) :
    CAP.Bernstein.pEval Q (biased P Q.aH pM r) x y z = rv x y z F := by
  obtain ⟨g, hg, hgl, hgc⟩ := array_of_rep hT hW h1 haH hB hlt hr pM hpM
  have hdeg : F.totalDegree ≤ Q.n := hB.totalDegree_le.trans hT.deg
  rw [rv_eq, sum_support_cube F Q.n hdeg (fun m => x ^ m 0 * y ^ m 1 * z ^ m 2)]
  unfold CAP.Bernstein.pEval
  refine sum_congr rfl fun e3 h3 => sum_congr rfl fun e2 h2 => sum_congr rfl fun e1 h1' => ?_
  have hidx : e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3) < (Q.n + 1) * (Q.n + 1) * (Q.n + 1) := by
    have a1 := mem_range.mp h1'
    have a2 := mem_range.mp h2
    have a3 := mem_range.mp h3
    calc e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3) < (Q.n + 1) + (Q.n + 1) * (e2 + (Q.n + 1) * e3) := by omega
      _ = (Q.n + 1) * (e2 + (Q.n + 1) * e3 + 1) := by ring
      _ ≤ (Q.n + 1) * ((Q.n + 1) * (e3 + 1)) := Nat.mul_le_mul_left _ (by
          calc e2 + (Q.n + 1) * e3 + 1 ≤ (Q.n + 1) + (Q.n + 1) * e3 := by omega
            _ = (Q.n + 1) * (e3 + 1) := by ring)
      _ ≤ (Q.n + 1) * ((Q.n + 1) * (Q.n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a3)
      _ = (Q.n + 1) * (Q.n + 1) * (Q.n + 1) := by ring
  have hcoef : CAP.Bernstein.coef Q (biased P Q.aH pM r) (e1 + (Q.n + 1) * (e2 + (Q.n + 1) * e3))
      = coeff (mk3 e1 e2 e3) F := by
    unfold CAP.Bernstein.coef
    rw [hg, hV, slot_packSum P.W _ g (fun e _ => hgl e) _ hidx]
    exact hgc e1 e2 e3 (mem_range.mp h1') (mem_range.mp h2)
  rw [hcoef, (mk3_apply e1 e2 e3).1, (mk3_apply e1 e2 e3).2.1, (mk3_apply e1 e2 e3).2.2]
  ring

/-! ## The residual and a generator -/

theorem cubeOk_iff (P : Params) (Q : CAP.Bernstein.Params) : cubeOk P Q = true →
    Q.V = P.W ∧ 1 ≤ Q.aH ∧ Q.aH ≤ P.W ∧ (Q.c1 = 0 ∧ Q.w1 = 2 ∧ Q.o1 = 1 ∧ Q.q1 = 1)
      ∧ (Q.c2 = 0 ∧ Q.w2 = 2 ∧ Q.o2 = 1 ∧ Q.q2 = 1) ∧ (Q.c3 = 0 ∧ Q.w3 = 2 ∧ Q.o3 = 1 ∧ Q.q3 = 1) := by
  intro h
  unfold cubeOk at h
  simp only [Bool.and_eq_true, nat_beq_iff, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩, b4⟩, c1⟩, c2⟩, c3⟩, c4⟩, d1⟩, d2⟩, d3⟩, d4⟩ := h
  exact ⟨a1, a2, a3, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩

/-- **The polynomial of the array of the residual.** It is the left-hand side of the triple type minus its
constant minus a polynomial that is nonnegative where the generators of the weights are nonnegative. -/
theorem resPp_eval (P : Params) (T : Ty) (Q : CAP.Bernstein.Params) (hL : LayoutInj P.D P.k1 P.k2)
    (hflags : flags P T = true) (hT : Tensor P Q.n) (hc : cubeOk P Q = true)
    (hbound : bound P T 0 0 < 2 ^ (Q.aH - 1)) :
    ∃ WP : Poly,
      (∀ ρ : Poly →+* ℝ, (∀ w ∈ T.weights, ∀ g ∈ w.gens,
        0 ≤ ρ (genV (EP P) (affV T.bu (X 0)) (affV T.bv (X 1)) (affV T.bt (X 2)) g)) → 0 ≤ ρ WP) ∧
      ∀ x y z : ℝ, CAP.Bernstein.pEval Q (resPp P T Q.aH) x y z
        = lamV P T ((2 : ℝ) ^ P.m) (affV T.bu x) (affV T.bv y) (affV T.bt z) - ((T.c2p : ℝ) - (T.c2n : ℝ))
          - rv x y z WP := by
  set pM := Nat.shiftLeft 1 (Nat.mul P.W P.slots) with hpM
  set mM := Nat.sub pM 1 with hmM
  have hM : Mod P pM mM := mod_of P
  obtain ⟨hpar, hbu, hbv, hbt, hs1, hs2, hs3, hr1, hr2, hr3, hwok⟩ := (flags_iff P T).mp hflags
  obtain ⟨hk1, hk, hslots, hD, hG, hP, hw1, hw⟩ := (paramsOk_iff P).mp hpar
  obtain ⟨_, hl1, hR1⟩ := (shareOk_iff P T.s1).mp hs1
  obtain ⟨_, hl2, hR2⟩ := (shareOk_iff P T.s2).mp hs2
  obtain ⟨_, hl3, hR3⟩ := (shareOk_iff P T.s3).mp hs3
  obtain ⟨hV, haH1, haH, -, -, -⟩ := cubeOk_iff P Q hc
  have hdD : P.d ≤ P.D := by omega
  have hW1 : 1 ≤ P.W := le_trans hw1 hw
  set u := aff pM mM T.bu (Nat.shiftLeft 1 P.W) with hu_def
  set v := aff pM mM T.bv (Nat.shiftLeft 1 (Nat.mul P.W P.k1)) with hv_def
  set t := aff pM mM T.bt (Nat.shiftLeft 1 (Nat.mul P.W P.k2)) with ht_def
  set uP : Poly := affV T.bu (X 0) with huP
  set vP : Poly := affV T.bv (X 1) with hvP
  set tP : Poly := affV T.bt (X 2) with htP
  have hu : Rep P u uP := aff_rep hM T.bu (rep_X0 P)
  have hv : Rep P v vP := aff_rep hM T.bv (rep_X1 P)
  have ht : Rep P t tP := aff_rep hM T.bt (rep_X2 P)
  have bu : Bd uP (2 ^ P.m) 1 := aff_bd T.bu hbu 0
  have bv : Bd vP (2 ^ P.m) 1 := aff_bd T.bv hbv 1
  have bt : Bd tP (2 ^ P.m) 1 := aff_bd T.bt hbt 2
  have hsh1 := shareVal_rep hM hu hdD hG T.s1 hl1 hR1 (fact P.d)
  have hsh2 := shareVal_rep hM hv hdD hG T.s2 hl2 hR2 (fact P.d)
  have hsh3 := shareVal_rep hM ht hdD hG T.s3 hl3 hR3 (fact P.d)
  have hro1 := rootedVal_rep hM hu hv ht hdD T.r1 hr1
  have hro2 := rootedVal_rep hM hu ht hv hdD T.r2 hr2
  have hro3 := rootedVal_rep hM hv ht hu hdD T.r3 hr3
  obtain ⟨WP, hrW, hbW, hnW⟩ := weightsGo_exists hM hL hk1 hk hslots hw1 hw hD hu hv ht bu bv bt T.weights hwok
  set RP : Poly := lamV P T (EP P) uP vP tP - C (((T.c2p : ℕ) : ℤ) - ((T.c2n : ℕ) : ℤ)) - WP with hRP
  have hres : Rep P (residual P T pM mM) RP := by
    have hA := (((Rep.smul (T.s2.mult * T.s3.mult) hsh1).add (Rep.smul (T.s1.mult * T.s3.mult) hsh2)).add
      (Rep.smul (T.s1.mult * T.s2.mult) hsh3)).add (Rep.natCast T.c2n)
    have hB := ((((Rep.smul (2 * (T.s1.mult * T.s2.mult * T.s3.mult)) (((hro1.add hro2).add hro3).land hM)).shiftLeft
      P.aF).add (Rep.natCast T.c2p))).add (hrW 0 0 Rep.zero)
    refine (hA.subM hM hB).congr ?_
    rw [hRP]
    unfold lamV
    rw [C_two_pow, map_sub]
    simp only [C_natCast']
    push_cast
    ring
  have bRP : Bd RP (fact P.d * (T.s2.mult * T.s3.mult * nShare P T.s1 + T.s1.mult * T.s3.mult * nShare P T.s2
        + T.s1.mult * T.s2.mult * nShare P T.s3)
      + 2 ^ P.aF * (2 * (T.s1.mult * T.s2.mult * T.s3.mult) * (3 * nRooted P)) + T.c2p + T.c2n
      + nWeightsGo P T.weights 0) P.D := by
    have b1 := shareV_bd hD hG hP bu T.s1 hl1 hR1
    have b2 := shareV_bd hD hG hP bv T.s2 hl2 hR2
    have b3 := shareV_bd hD hG hP bt T.s3 hl3 hR3
    have c1 := rootedV_bd hD hG bu bv bt T.r1 hr1
    have c2 := rootedV_bd hD hG bu bt bv T.r2 hr2
    have c3 := rootedV_bd hD hG bv bt bu T.r3 hr3
    have hlam : Bd (lamV P T (EP P) uP vP tP)
        (fact P.d * (T.s2.mult * T.s3.mult * nShare P T.s1 + T.s1.mult * T.s3.mult * nShare P T.s2
          + T.s1.mult * T.s2.mult * nShare P T.s3)
        + 2 ^ P.aF * (2 * (T.s1.mult * T.s2.mult * T.s3.mult) * (3 * nRooted P))) P.D := by
      unfold lamV
      have s1 := ((Bd.smul (T.s2.mult * T.s3.mult) b1).add (Bd.smul (T.s1.mult * T.s3.mult) b2)).add
        (Bd.smul (T.s1.mult * T.s2.mult) b3)
      have s2 := Bd.smul (fact P.d) s1
      have r1 := (Bd.smul (2 * (T.s1.mult * T.s2.mult * T.s3.mult)) ((c1.add c2).add c3))
      have r2 := (bd_two_pow P.aF).mul r1
      rw [zero_add] at r2
      refine ((s2.sub r2).mono (le_of_eq ?_) le_rfl).congr ?_
      · ring
      · simp only [C_natCast']
        ring
    have hcc : Bd (C (((T.c2p : ℕ) : ℤ) - ((T.c2n : ℕ) : ℤ)) : Poly) (T.c2p + T.c2n) P.D := by
      have := ((Bd.natCast T.c2p).sub (Bd.natCast T.c2n)).mono le_rfl (Nat.zero_le P.D)
      rwa [← map_sub] at this
    exact (hlam.sub hcc).sub hbW |>.mono (le_of_eq (by ring)) le_rfl
  have hBlt : fact P.d * (T.s2.mult * T.s3.mult * nShare P T.s1 + T.s1.mult * T.s3.mult * nShare P T.s2
        + T.s1.mult * T.s2.mult * nShare P T.s3)
      + 2 ^ P.aF * (2 * (T.s1.mult * T.s2.mult * T.s3.mult) * (3 * nRooted P)) + T.c2p + T.c2n
      + nWeightsGo P T.weights 0 < 2 ^ (Q.aH - 1) := by
    refine lt_of_le_of_lt ?_ hbound
    rw [bound_eq]
    have h1 : 1 ≤ 2 ^ P.D := Nat.one_le_two_pow
    calc _ ≤ 2 ^ P.D * (fact P.d * (T.s2.mult * T.s3.mult * nShare P T.s1 + T.s1.mult * T.s3.mult * nShare P T.s2
          + T.s1.mult * T.s2.mult * nShare P T.s3)
        + 2 ^ P.aF * (2 * (T.s1.mult * T.s2.mult * T.s3.mult) * (3 * nRooted P)) + T.c2p + T.c2n
        + nWeightsGo P T.weights 0) := Nat.le_mul_of_pos_left _ h1
      _ ≤ _ := Nat.le_add_right _ _
  have hpM2 : pM = 2 ^ (P.W * P.slots) := by
    show 1 <<< (P.W * P.slots) = _
    rw [Nat.one_shiftLeft]
  refine ⟨WP, fun ρ hρ => hnW ρ hρ, fun x y z => ?_⟩
  have key := pEval_of_rep hT hW1 hV haH1 haH bRP hBlt hres pM hpM2 x y z
  have e : resPp P T Q.aH = biased P Q.aH pM (residual P T pM mM) := rfl
  rw [e, key, hRP, map_sub, map_sub, map_lamV, rv_EP, huP, hvP, htP, map_affV, map_affV, map_affV, rv_X0, rv_X1,
    rv_X2]
  simp only [map_sub, map_natCast]

/-- **The polynomial of the array of a generator.** -/
theorem genPp_eval (P : Params) (T : Ty) (g : Gen) (Q : CAP.Bernstein.Params) (hflags : flags P T = true)
    (hT : Tensor P Q.n) (hc : cubeOk P Q = true) (hg : termsOk g.deg g.terms = true) (hgD : g.deg ≤ P.D)
    (hbound : nGen P g < 2 ^ (Q.aH - 1)) (x y z : ℝ) :
    CAP.Bernstein.pEval Q (genPp P T g Q.aH) x y z
      = genV ((2 : ℝ) ^ P.m) (affV T.bu x) (affV T.bv y) (affV T.bt z) g := by
  set pM := Nat.shiftLeft 1 (Nat.mul P.W P.slots) with hpM
  set mM := Nat.sub pM 1 with hmM
  have hM : Mod P pM mM := mod_of P
  obtain ⟨hpar, hbu, hbv, hbt, -, -, -, -, -, -, -⟩ := (flags_iff P T).mp hflags
  obtain ⟨hk1, hk, hslots, hD, hG, hP, hw1, hw⟩ := (paramsOk_iff P).mp hpar
  obtain ⟨hV, haH1, haH, -, -, -⟩ := cubeOk_iff P Q hc
  have hW1 : 1 ≤ P.W := le_trans hw1 hw
  set uP : Poly := affV T.bu (X 0) with huP
  set vP : Poly := affV T.bv (X 1) with hvP
  set tP : Poly := affV T.bt (X 2) with htP
  have hu : Rep P (aff pM mM T.bu (Nat.shiftLeft 1 P.W)) uP := aff_rep hM T.bu (rep_X0 P)
  have hv : Rep P (aff pM mM T.bv (Nat.shiftLeft 1 (Nat.mul P.W P.k1))) vP := aff_rep hM T.bv (rep_X1 P)
  have ht : Rep P (aff pM mM T.bt (Nat.shiftLeft 1 (Nat.mul P.W P.k2))) tP := aff_rep hM T.bt (rep_X2 P)
  have bu : Bd uP (2 ^ P.m) 1 := aff_bd T.bu hbu 0
  have bv : Bd vP (2 ^ P.m) 1 := aff_bd T.bv hbv 1
  have bt : Bd tP (2 ^ P.m) 1 := aff_bd T.bt hbt 2
  have hrep := gen_rep hM hu hv ht g
  have hbd : Bd (genV (EP P) uP vP tP g) (nGen P g) P.D := by
    have := genV_bd bu bv bt g.deg g.terms hg
    rw [← nGen_eq] at this
    exact this.mono le_rfl hgD
  have hpM2 : pM = 2 ^ (P.W * P.slots) := by
    show 1 <<< (P.W * P.slots) = _
    rw [Nat.one_shiftLeft]
  have key := pEval_of_rep hT hW1 hV haH1 haH hbd hbound hrep pM hpM2 x y z
  have e : genPp P T g Q.aH = biased P Q.aH pM (genGo P pM mM (aff pM mM T.bu (Nat.shiftLeft 1 P.W))
      (aff pM mM T.bv (Nat.shiftLeft 1 (Nat.mul P.W P.k1))) (aff pM mM T.bt (Nat.shiftLeft 1 (Nat.mul P.W P.k2)))
      g.deg g.terms 0 0) := rfl
  rw [e, key, map_genV, rv_EP, huP, hvP, htP, map_affV, map_affV, map_affV, rv_X0, rv_X1, rv_X2]

/-! ## The inequality of a triple type -/

/-- **The inequality of a triple type by subdivision.** -/
theorem tyHolds_of_pair {P : Params} {T : Ty} {g : Gen} {Qh Qg : CAP.Bernstein.Params} {Pt : CAP.BernPair.Params}
    {Ch rh Cg rg xh xg : ℕ} (hw : ∃ w ∈ T.weights, g ∈ w.gens)
    (hh : hOk P T Qh Ch Pt.Ah rh Pt.V xh = true) (hg : gOk P T g Qg Cg Pt.Ag rg Pt.V xg = true)
    (hn : Qh.n = Pt.n) (hn' : Qg.n = Pt.n) (hpre : CAP.BernPair.preOk Pt = true)
    (hgood : CAP.BernPair.Good Pt xh xg) : TyHolds P T := by
  intro x y z hx hy hz hgens
  have hh' : (flags P T && tensorOk P Qh.n && cubeOk P Qh
      && Nat.blt (bound P T 0 0) (Nat.shiftLeft 1 (Nat.sub Qh.aH 1))
      && CAP.BernPair.stageOk Qh 0 (resPp P T Qh.aH) Ch Pt.Ah rh Pt.V xh) = true := hh
  have hg' : (flags P T && tensorOk P Qg.n && cubeOk P Qg && termsOk g.deg g.terms && Nat.ble g.deg P.D
      && Nat.blt (nGen P g) (Nat.shiftLeft 1 (Nat.sub Qg.aH 1))
      && CAP.BernPair.stageOk Qg 1 (genPp P T g Qg.aH) Cg Pt.Ag rg Pt.V xg) = true := hg
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hh' hg'
  obtain ⟨⟨⟨⟨hfl, hten⟩, hcu⟩, hbo⟩, hst⟩ := hh'
  obtain ⟨⟨⟨⟨⟨⟨gfl, gten⟩, gcu⟩, gterms⟩, gdeg⟩, gbo⟩, gst⟩ := hg'
  have hbo' : bound P T 0 0 < 2 ^ (Qh.aH - 1) := by
    have : bound P T 0 0 < 1 <<< (Qh.aH - 1) := hbo
    rwa [Nat.one_shiftLeft] at this
  have gbo' : nGen P g < 2 ^ (Qg.aH - 1) := by
    have : nGen P g < 1 <<< (Qg.aH - 1) := gbo
    rwa [Nat.one_shiftLeft] at this
  obtain ⟨WP, hWP, hres⟩ := resPp_eval P T Qh (layoutInj_tensor (tensor_of hten)) hfl (tensor_of hten) hcu hbo'
  have hgen := genPp_eval P T g Qg gfl (tensor_of gten) gcu gterms gdeg gbo' x y z
  obtain ⟨-, -, -, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩⟩ := cubeOk_iff P Qh hcu
  obtain ⟨-, -, -, ⟨a1', a2', a3', a4'⟩, ⟨b1', b2', b3', b4'⟩, ⟨c1', c2', c3', c4'⟩⟩ := cubeOk_iff P Qg gcu
  have hbox : CAP.BernPair.SameBox Qh Qg :=
    ⟨hn'.trans hn.symm, a1'.trans a1.symm, a2'.trans a2.symm, a3'.trans a3.symm, a4'.trans a4.symm,
      b1'.trans b1.symm, b2'.trans b2.symm, b3'.trans b3.symm, b4'.trans b4.symm,
      c1'.trans c1.symm, c2'.trans c2.symm, c3'.trans c3.symm, c4'.trans c4.symm⟩
  obtain ⟨w, hwT, hgw⟩ := hw
  have hG0 : 0 ≤ CAP.Bernstein.pEval Qg (genPp P T g Qg.aH) x y z := by
    rw [hgen]
    exact hgens w hwT g hgw
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  have key := CAP.BernPair.pair_sound Qh Qg Pt (resPp P T Qh.aH) (genPp P T g Qg.aH) Ch Cg rh rg xh xg hn hbox
    (CAP.BernPair.pre_of Pt hpre) hst gst hgood x y z
    (by rw [a1, a3, a4]; norm_num; linarith [hx'.1]) (by rw [a1, a2, a3, a4]; norm_num; linarith [hx'.2])
    (by rw [b1, b3, b4]; norm_num; linarith [hy'.1]) (by rw [b1, b2, b3, b4]; norm_num; linarith [hy'.2])
    (by rw [c1, c3, c4]; norm_num; linarith [hz'.1]) (by rw [c1, c2, c3, c4]; norm_num; linarith [hz'.2]) hG0
  rw [hres] at key
  have hWnn : 0 ≤ rv x y z WP := by
    refine hWP (rv x y z) fun w' hw' g' hg' => ?_
    rw [map_genV, rv_EP, map_affV, map_affV, map_affV, rv_X0, rv_X1, rv_X2]
    exact hgens w' hw' g' hg'
  linarith

end CAP.Wsos
