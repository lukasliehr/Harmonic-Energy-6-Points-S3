module

public import CAP.Subdivision.BernSound
public import CAP.Subdivision.PairKernel

/-!
# The sign of a polynomial where a second polynomial is nonnegative, on a box: soundness of the checker

**Theorem** (`CAP.BernPair.pair_sound`). Let `Ph`, `Pg` be parameters of `CAP.Bernstein` with the same box, let
the tests of the root (`stageOk`) be accepted for the data `Pph` of `h` and for the data `Ppg` of `g`, with the
arrays `xh`, `xg`, and let the statement `Good` hold for these arrays. Then for all real `x₁, x₂, x₃` of the box,

  `0 ≤ g(x)` implies `0 ≤ h(x)`,

where `h = pEval Ph Pph` and `g = pEval Pg Ppg` are the polynomials of the data (`CAP.Bernstein.pEval`).

`Good` follows from accepted trees: `tree_good` (a tree, also a part of a divided tree: `part_good`) and
`split_good` (the statement for the two halves gives the statement for the array).

The proof follows that of `CAP.Bernstein.check_sound`. `Good P xh xg` states: if the weighted sum of the array
`xg` at a point `(u, v)` is at most its offset `Ag` times that of the binomial array, then the weighted sum of
`xh` is at least `Ah` times that of the binomial array. At a split both weighted sums are bounded from above by
the weighted sums before the split, which gives the hypothesis for the half and the conclusion for the array.
-/

@[expose] public section

namespace CAP.BernPair

open Finset Polynomial CAP CAP.Bernstein

theorem frc {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := rfl

/-! ## The conditions on the parameters -/

/-- The conditions on the parameters that the tree needs. -/
def Pre (P : Params) : Prop :=
  1 ≤ P.V ∧ P.n ≤ P.V ∧ (2 * P.Ah + 1) * 2 ^ (3 * P.n) < 2 ^ (P.V - 1)
    ∧ (2 * P.Ag + 1) * 2 ^ (3 * P.n) < 2 ^ (P.V - 1)

theorem pre_of (P : Params) (h : preOk P = true) : Pre P := by
  have h' : (Nat.ble 1 P.V && Nat.ble P.n P.V
      && Nat.blt ((2 * P.Ah + 1) <<< (3 * P.n)) (1 <<< (P.V - 1))
      && Nat.blt ((2 * P.Ag + 1) <<< (3 * P.n)) (1 <<< (P.V - 1))) = true := h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.shiftLeft_eq, Nat.one_mul] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  exact ⟨h1, h2, h3, h4⟩

/-- An array that is at most `2 * A` times the binomial array has entries below `2 ^ (V - 1)`. -/
theorem ent_lt (n V A : ℕ) (hA : (2 * A + 1) * 2 ^ (3 * n) < 2 ^ (V - 1)) (f : ℕ → ℕ)
    (hf : ∀ e, e < (n + 1) * (n + 1) * (n + 1) → f e ≤ 2 * A * cJ n e) (e : ℕ)
    (he : e < (n + 1) * (n + 1) * (n + 1)) : f e < 2 ^ (V - 1) :=
  calc f e ≤ 2 * A * cJ n e := hf e he
    _ ≤ 2 * A * 2 ^ (3 * n) := Nat.mul_le_mul_left _ (cJ_le n e)
    _ ≤ (2 * A + 1) * 2 ^ (3 * n) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ < 2 ^ (V - 1) := hA

theorem Jv_nonneg (n : ℕ) (u v : ℕ → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) : 0 ≤ Jv n u v := by
  unfold Jv
  have : ∀ a, 0 ≤ (u a + v a) ^ n := fun a => pow_nonneg (add_nonneg (hu a) (hv a)) _
  exact mul_nonneg (mul_nonneg (this 0) (this 1)) (this 2)

theorem Phi_nonneg (n : ℕ) (u v : ℕ → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (f : ℕ → ℕ) :
    0 ≤ Phi (n + 1) (hwω n u v) f :=
  sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (W3_hw_nonneg n u v hu hv e)

theorem Phi_cJ' (n : ℕ) (u v : ℕ → ℝ) : Phi (n + 1) (hwω n u v) (cJ n) = Jv n u v := by
  rw [Phi_cJ]
  rfl

/-- The binomial array of the tree. -/
theorem binomJ_bp (P : Params) :
    binomJ (bp P) = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (cJ P.n) :=
  binomJ_eq (bp P)

/-! ## The statement of the tree -/

/-- The statement that the tree part of the checker proves for the numbers `xh`, `xg`: for arrays with these
numbers that are at most `2 * Ah`, respectively `2 * Ag`, times the binomial array, and at every point `(u, v)`
with nonnegative coordinates: if the weighted sum of the second array is at most `Ag` times that of the binomial
array, then the weighted sum of the first one is at least `Ah` times that of the binomial array. -/
def Good (P : Params) (xh xg : ℕ) : Prop :=
  ∀ fh fg : ℕ → ℕ, xh = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) fh →
    xg = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) fg →
    (∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → fh e ≤ 2 * P.Ah * cJ P.n e) →
    (∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → fg e ≤ 2 * P.Ag * cJ P.n e) →
    ∀ u v : ℕ → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
      Phi (P.n + 1) (hwω P.n u v) fg ≤ (P.Ag : ℝ) * Jv P.n u v →
      (P.Ah : ℝ) * Jv P.n u v ≤ Phi (P.n + 1) (hwω P.n u v) fh

/-- A leaf with a multiplier. -/
theorem leaf_good (P : Params) (hp : Pre P) (M xh xg : ℕ)
    (h : leafOk P (binomJ (bp P)) M xh xg = true) : Good P xh xg := by
  intro fh fg hXh hXg hfh hfg u v hu hv hprem
  obtain ⟨hV, hn, hAh, hAg⟩ := hp
  have h' : (Nat.blt ((2 * (P.Ah <<< P.rho + M * P.Ag) + 1) <<< (3 * P.n)) (1 <<< (P.V - 1))
      && UniPos.geTest P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (xh <<< P.rho + M * xg)
        ((P.Ah <<< P.rho + M * P.Ag) * binomJ (bp P))) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h'
  obtain ⟨hF, hge⟩ := h'
  have e1 : xh * 2 ^ P.rho + M * xg
      = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (fun e => 2 ^ P.rho * fh e + M * fg e) := by
    rw [packSum_add, packSum_mul, packSum_mul, hXh, hXg, mul_comm]
  have e2 : (P.Ah * 2 ^ P.rho + M * P.Ag) * binomJ (bp P)
      = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (fun e => (P.Ah * 2 ^ P.rho + M * P.Ag) * cJ P.n e) := by
    rw [packSum_mul, binomJ_bp]
  rw [e1, e2] at hge
  have b1 : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → 2 ^ P.rho * fh e + M * fg e < 2 ^ (P.V - 1) := by
    intro e he
    have a1 : 2 ^ P.rho * fh e ≤ 2 ^ P.rho * (2 * P.Ah * cJ P.n e) := Nat.mul_le_mul_left _ (hfh e he)
    have a2 : M * fg e ≤ M * (2 * P.Ag * cJ P.n e) := Nat.mul_le_mul_left _ (hfg e he)
    calc 2 ^ P.rho * fh e + M * fg e
        ≤ 2 * (P.Ah * 2 ^ P.rho + M * P.Ag) * cJ P.n e := by
          calc 2 ^ P.rho * fh e + M * fg e
              ≤ 2 ^ P.rho * (2 * P.Ah * cJ P.n e) + M * (2 * P.Ag * cJ P.n e) := Nat.add_le_add a1 a2
            _ = 2 * (P.Ah * 2 ^ P.rho + M * P.Ag) * cJ P.n e := by ring
      _ ≤ 2 * (P.Ah * 2 ^ P.rho + M * P.Ag) * 2 ^ (3 * P.n) := Nat.mul_le_mul_left _ (cJ_le P.n e)
      _ ≤ (2 * (P.Ah * 2 ^ P.rho + M * P.Ag) + 1) * 2 ^ (3 * P.n) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ < 2 ^ (P.V - 1) := hF
  have b2 : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) →
      (P.Ah * 2 ^ P.rho + M * P.Ag) * cJ P.n e < 2 ^ (P.V - 1) := by
    intro e _
    calc (P.Ah * 2 ^ P.rho + M * P.Ag) * cJ P.n e
        ≤ (P.Ah * 2 ^ P.rho + M * P.Ag) * 2 ^ (3 * P.n) := Nat.mul_le_mul_left _ (cJ_le P.n e)
      _ ≤ (2 * (P.Ah * 2 ^ P.rho + M * P.Ag) + 1) * 2 ^ (3 * P.n) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ (P.V - 1) := hF
  have key := UniPos.geTest_sound P.V _ (fun e => 2 ^ P.rho * fh e + M * fg e)
    (fun e => (P.Ah * 2 ^ P.rho + M * P.Ag) * cJ P.n e) hV b1 b2 hge
  have hm := Phi_mono (P.n + 1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv) key
  rw [Phi_smul, Phi_add, Phi_smul, Phi_smul, Phi_cJ'] at hm
  push_cast at hm
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 ^ P.rho := by positivity
  have h3 : (2 : ℝ) ^ P.rho * ((P.Ah : ℝ) * Jv P.n u v) ≤ 2 ^ P.rho * Phi (P.n + 1) (hwω P.n u v) fh := by
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hprem)]
  exact le_of_mul_le_mul_left h3 h2

/-- A leaf on which the second polynomial is negative. -/
theorem out_good (P : Params) (hp : Pre P) (xh xg : ℕ) (h : outOk P (binomJ (bp P)) xg = true) :
    Good P xh xg := by
  intro fh fg hXh hXg hfh hfg u v hu hv hprem
  obtain ⟨hV, hn, hAh, hAg⟩ := hp
  have h' : UniPos.geTest P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) xg ((P.Ag + 1) * binomJ (bp P)) = true := h
  rw [hXg, binomJ_bp, ← packSum_mul] at h'
  have b2 : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → (P.Ag + 1) * cJ P.n e < 2 ^ (P.V - 1) := by
    intro e _
    calc (P.Ag + 1) * cJ P.n e ≤ (P.Ag + 1) * 2 ^ (3 * P.n) := Nat.mul_le_mul_left _ (cJ_le P.n e)
      _ ≤ (2 * P.Ag + 1) * 2 ^ (3 * P.n) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ (P.V - 1) := hAg
  have key := UniPos.geTest_sound P.V _ fg (fun e => (P.Ag + 1) * cJ P.n e) hV
    (ent_lt P.n P.V P.Ag hAg fg hfg) b2 h'
  have hm := Phi_mono (P.n + 1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv) key
  rw [Phi_smul, Phi_cJ'] at hm
  push_cast at hm
  have hJ := Jv_nonneg P.n u v hu hv
  have hJ0 : Jv P.n u v = 0 := by nlinarith
  rw [hJ0, mul_zero]
  exact Phi_nonneg P.n u v hu hv fh

/-! ## A split -/

/-- The numbers of the two halves of an array that is at most `2 * A` times the binomial array. -/
theorem child_rep (Q : CAP.Bernstein.Params) (A a : ℕ) (hV : 1 ≤ Q.V) (hn : Q.n ≤ Q.V)
    (hA : (2 * A + 1) * 2 ^ (3 * Q.n) < 2 ^ (Q.V - 1)) (f : ℕ → ℕ)
    (hf : ∀ e, e < (Q.n + 1) * (Q.n + 1) * (Q.n + 1) → f e ≤ 2 * A * cJ Q.n e) :
    child Q a 0 (packSum Q.V ((Q.n + 1) * (Q.n + 1) * (Q.n + 1)) f)
        = packSum Q.V ((Q.n + 1) * (Q.n + 1) * (Q.n + 1))
            (act (stride (Q.n + 1) (min a 2)) (Q.n + 1) (tab (col2 1 2 1 0 Q.n)) (fun e => f e / 2 ^ Q.n)) ∧
      child Q a 1 (packSum Q.V ((Q.n + 1) * (Q.n + 1) * (Q.n + 1)) f)
        = packSum Q.V ((Q.n + 1) * (Q.n + 1) * (Q.n + 1))
            (act (stride (Q.n + 1) (min a 2)) (Q.n + 1) (tab (col2 1 0 1 2 Q.n)) (fun e => f e / 2 ^ Q.n)) := by
  have hV2 : 2 ^ (Q.V - 1) ≤ 2 ^ Q.V := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hfV : ∀ e, e < (Q.n + 1) * (Q.n + 1) * (Q.n + 1) → f e < 2 ^ Q.V := fun e he =>
    lt_of_lt_of_le (ent_lt Q.n Q.V A hA f hf e he) hV2
  have hf'V : ∀ e, e < (Q.n + 1) * (Q.n + 1) * (Q.n + 1) → f e / 2 ^ Q.n < 2 ^ Q.V := fun e he =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (hfV e he)
  constructor
  · show half Q.n (sel a (vs1 Q) (vs2 Q) (vs3 Q)) (sel a (msk1 Q) (msk2 Q) (msk3 Q)) (floorN Q _) = _
    rw [(geom Q a).1, (geom Q a).2, floorN_eq Q hV hn f hfV, half_rep Q.V Q.n (min a 2) hV _ hf'V]
  · show halfR Q.n (sel a (vs1 Q) (vs2 Q) (vs3 Q)) (sel a (msk1 Q) (msk2 Q) (msk3 Q)) (floorN Q _) = _
    rw [(geom Q a).1, (geom Q a).2, floorN_eq Q hV hn f hfV, halfR_rep Q.V Q.n (min a 2) hV _ hf'V]

/-- Division of all entries by `2 ^ k`, rounded down, lowers the weighted sum by at least this factor. -/
theorem phi_floor (n k : ℕ) (u v : ℕ → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (f : ℕ → ℕ) :
    (2 : ℝ) ^ k * Phi (n + 1) (hwω n u v) (fun e => f e / 2 ^ k) ≤ Phi (n + 1) (hwω n u v) f := by
  have h0 := Phi_mono (n + 1) (hwω n u v) (W3_hw_nonneg n u v hu hv)
    (f := fun e => 2 ^ k * (f e / 2 ^ k)) (g := f) (fun e _ => Nat.mul_div_le (f e) (2 ^ k))
  rw [Phi_smul] at h0
  push_cast at h0
  exact h0

/-- The weighted sum of the half of `half` at the point of this half. -/
theorem phi_half (n a : ℕ) (ha : a ≤ 2) (u v : ℕ → ℝ) (g : ℕ → ℕ) :
    Phi (n + 1) (hwω n u (updR v a ((v a - u a) / 2)))
        (act (stride (n + 1) a) (n + 1) (tab (col2 1 2 1 0 n)) g)
      = Phi (n + 1) (hwω n u v) g := by
  rw [Phi_col2 n a ha]
  refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
  unfold hwω
  by_cases hb : b = a
  · rw [hb, updR_self, updR_self, updR_self]
    have ea : ((1 : ℕ) : ℝ) * u a + ((0 : ℕ) : ℝ) * ((v a - u a) / 2) = u a := by
      push_cast
      ring
    have eb : ((1 : ℕ) : ℝ) * u a + ((2 : ℕ) : ℝ) * ((v a - u a) / 2) = v a := by
      push_cast
      ring
    rw [ea, eb]
  · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]

/-- The weighted sum of the half of `halfR` at the point of this half. -/
theorem phi_halfR (n a : ℕ) (ha : a ≤ 2) (u v : ℕ → ℝ) (g : ℕ → ℕ) :
    Phi (n + 1) (hwω n (updR u a (v a)) (updR v a ((u a - v a) / 2)))
        (act (stride (n + 1) a) (n + 1) (tab (col2 1 0 1 2 n)) g)
      = Phi (n + 1) (hwω n u v) g := by
  rw [Phi_col2 n a ha]
  refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
  unfold hwω
  by_cases hb : b = a
  · rw [hb, updR_self, updR_self, updR_self, updR_self]
    have ea : ((1 : ℕ) : ℝ) * v a + ((2 : ℕ) : ℝ) * ((u a - v a) / 2) = u a := by
      push_cast
      ring
    have eb : ((1 : ℕ) : ℝ) * v a + ((0 : ℕ) : ℝ) * ((u a - v a) / 2) = v a := by
      push_cast
      ring
    rw [ea, eb]
  · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]

/-- A split: the statement for the two halves gives the statement for the arrays. -/
theorem split_good (P : Params) (hp : Pre P) (a xh xg : ℕ)
    (hl : Good P (child (bp P) a 0 xh) (child (bp P) a 0 xg))
    (hr : Good P (child (bp P) a 1 xh) (child (bp P) a 1 xg)) : Good P xh xg := by
  intro fh fg hXh hXg hfh hfg u v hu hv hprem
  obtain ⟨hV, hn, hAh, hAg⟩ := hp
  have ha2 : min a 2 ≤ 2 := Nat.min_le_right a 2
  have eh : child (bp P) a 0 xh = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
        (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => fh e / 2 ^ P.n)) ∧
      child (bp P) a 1 xh = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
        (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => fh e / 2 ^ P.n)) := by
    rw [hXh]
    exact child_rep (bp P) P.Ah a hV hn hAh fh hfh
  have eg : child (bp P) a 0 xg = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
        (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => fg e / 2 ^ P.n)) ∧
      child (bp P) a 1 xg = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
        (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => fg e / 2 ^ P.n)) := by
    rw [hXg]
    exact child_rep (bp P) P.Ag a hV hn hAg fg hfg
  obtain ⟨eh0', eh1'⟩ := eh
  obtain ⟨eg0', eg1'⟩ := eg
  have h2pos : (0 : ℝ) < 2 ^ P.n := by positivity
  have flh := phi_floor P.n P.n u v hu hv fh
  have flg := phi_floor P.n P.n u v hu hv fg
  rcases le_total (u (min a 2)) (v (min a 2)) with huv | huv
  · -- the point lies in the half of `half`
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e3 : (2 : ℝ) ^ P.n * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v u _ (fun _ _ => rfl) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self]; ring)
    have hpre' : Phi (P.n + 1) (hwω P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => fg e / 2 ^ P.n))
        ≤ (P.Ag : ℝ) * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)) := by
      rw [phi_half P.n (min a 2) ha2 u v]
      have : (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => fg e / 2 ^ P.n)
          ≤ 2 ^ P.n * ((P.Ag : ℝ) * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2))) := by
        calc (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => fg e / 2 ^ P.n)
            ≤ Phi (P.n + 1) (hwω P.n u v) fg := flg
          _ ≤ (P.Ag : ℝ) * Jv P.n u v := hprem
          _ = 2 ^ P.n * ((P.Ag : ℝ) * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2))) := by
            rw [← e3]
            ring
      exact le_of_mul_le_mul_left this h2pos
    have i := hl _ _ eh0' eg0' (half_bound P.n (min a 2) P.Ah ha2 1 2 1 0 linP_half fh hfh)
      (half_bound P.n (min a 2) P.Ag ha2 1 2 1 0 linP_half fg hfg) u _ hu hv' hpre'
    rw [phi_half P.n (min a 2) ha2 u v] at i
    calc (P.Ah : ℝ) * Jv P.n u v
        = 2 ^ P.n * ((P.Ah : ℝ) * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2))) := by
          rw [← e3]
          ring
      _ ≤ 2 ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => fh e / 2 ^ P.n) :=
          mul_le_mul_of_nonneg_left i h2pos.le
      _ ≤ Phi (P.n + 1) (hwω P.n u v) fh := flh
  · -- the point lies in the half of `halfR`
    have hu' : ∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        exact hv _
      · rw [updR_ne _ _ _ _ hb]
        exact hu b
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e3 : (2 : ℝ) ^ P.n * Jv P.n (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v _ _ (fun b hb => updR_ne _ _ _ _ hb) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self, updR_self]; ring)
    have hpre' : Phi (P.n + 1) (hwω P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => fg e / 2 ^ P.n))
        ≤ (P.Ag : ℝ) * Jv P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)) := by
      rw [phi_halfR P.n (min a 2) ha2 u v]
      have : (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => fg e / 2 ^ P.n)
          ≤ 2 ^ P.n * ((P.Ag : ℝ) * Jv P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2))) := by
        calc (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => fg e / 2 ^ P.n)
            ≤ Phi (P.n + 1) (hwω P.n u v) fg := flg
          _ ≤ (P.Ag : ℝ) * Jv P.n u v := hprem
          _ = 2 ^ P.n * ((P.Ag : ℝ) * Jv P.n (updR u (min a 2) (v (min a 2)))
              (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2))) := by
            rw [← e3]
            ring
      exact le_of_mul_le_mul_left this h2pos
    have i := hr _ _ eh1' eg1' (half_bound P.n (min a 2) P.Ah ha2 1 0 1 2 linP_halfR fh hfh)
      (half_bound P.n (min a 2) P.Ag ha2 1 0 1 2 linP_halfR fg hfg) _ _ hu' hv' hpre'
    rw [phi_halfR P.n (min a 2) ha2 u v] at i
    calc (P.Ah : ℝ) * Jv P.n u v
        = 2 ^ P.n * ((P.Ah : ℝ) * Jv P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2))) := by
          rw [← e3]
          ring
      _ ≤ 2 ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => fh e / 2 ^ P.n) :=
          mul_le_mul_of_nonneg_left i h2pos.le
      _ ≤ Phi (P.n + 1) (hwω P.n u v) fh := flh

/-- **The tree.** If the checker accepts the tree for the numbers `xh`, `xg`, the statement `Good` holds. -/
theorem tree_good (P : Params) (hp : Pre P) :
    ∀ (T : Tree) (xh xg : ℕ), treeOk P (binomJ (bp P)) T xh xg = true → Good P xh xg := by
  intro T
  induction T with
  | leaf M => exact fun xh xg h => leaf_good P hp M xh xg h
  | out => exact fun xh xg h => out_good P hp xh xg h
  | split a l r ihl ihr =>
    intro xh xg h
    have h' : (treeOk P (binomJ (bp P)) l (child (bp P) a 0 xh) (child (bp P) a 0 xg)
        && treeOk P (binomJ (bp P)) r (child (bp P) a 1 xh) (child (bp P) a 1 xg)) = true := h
    rw [Bool.and_eq_true] at h'
    exact split_good P hp a xh xg (ihl _ _ h'.1) (ihr _ _ h'.2)

/-- A part of a divided tree. -/
theorem part_good (P : Params) (hp : Pre P) (T : Tree) (xh xg : ℕ) (h : partOk P T xh xg = true) :
    Good P xh xg :=
  tree_good P hp T xh xg h

/-! ## The narrow form of an array -/

theorem narrowLvl_eq (V Vt s : ℕ) (inner : ℕ → ℕ) (X : ℕ) : ∀ cnt : ℕ,
    narrowLvl V Vt s inner X cnt = packSum (Vt * s) cnt (fun k => inner (slot (V * s) X k))
  | 0 => by
    show 0 = _
    simp [packSum]
  | cnt + 1 => by
    have e : narrowLvl V Vt s inner X (cnt + 1)
        = narrowLvl V Vt s inner X cnt + inner (slot (V * s) X cnt) <<< (Vt * s * cnt) := rfl
    rw [e, narrowLvl_eq V Vt s inner X cnt, packSum_succ_last, Nat.shiftLeft_eq]

/-- A slot of a packed number whose slots are packed numbers. -/
theorem slot_flat (w s M : ℕ) (g : ℕ → ℕ) (hg : ∀ j, j < s * M → g j < 2 ^ w) (i : ℕ) (hi : i < M) :
    slot (w * s) (packSum w (s * M) g) i = packSum w s (fun lo => g (lo + s * i)) := by
  rw [← packSum_flat w s M g]
  refine slot_packSum (w * s) M _ (fun k hk => ?_) i hi
  refine packSum_lt w s _ fun lo hlo => hg _ ?_
  calc lo + s * k < s + s * k := Nat.add_lt_add_right hlo _
    _ = s * (k + 1) := by ring
    _ ≤ s * M := Nat.mul_le_mul_left _ hk

/-- **The narrow form.** Every entry is divided by `2 ^ r`, rounded down, and reduced modulo `2 ^ Vt`. -/
theorem narrow_rep (V Vt r n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ e, e < (n + 1) * (n + 1) * (n + 1) → f e < 2 ^ V) :
    narrow V Vt r n (packSum V ((n + 1) * (n + 1) * (n + 1)) f)
      = packSum Vt ((n + 1) * (n + 1) * (n + 1)) (fun e => f e / 2 ^ r % 2 ^ Vt) := by
  have e0 : ∀ y : ℕ, (y >>> r) &&& mask Vt = y / 2 ^ r % 2 ^ Vt := fun y => by
    rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  show narrowLvl V Vt ((n + 1) * (n + 1))
      (fun X2 => narrowLvl V Vt (n + 1)
        (fun X1 => narrowLvl V Vt 1 (fun X0 => (X0 >>> r) &&& mask Vt) X1 (n + 1)) X2 (n + 1))
      (packSum V ((n + 1) * (n + 1) * (n + 1)) f) (n + 1) = _
  rw [narrowLvl_eq, ← packSum_flat Vt ((n + 1) * (n + 1)) (n + 1)]
  refine packSum_congr _ _ fun k3 hk3 => ?_
  rw [slot_flat V ((n + 1) * (n + 1)) (n + 1) f hf k3 hk3, narrowLvl_eq, ← packSum_flat Vt (n + 1) (n + 1)]
  refine packSum_congr _ _ fun k2 hk2 => ?_
  have hg : ∀ j, j < (n + 1) * (n + 1) → f (j + (n + 1) * (n + 1) * k3) < 2 ^ V := by
    intro j hj
    refine hf _ ?_
    calc j + (n + 1) * (n + 1) * k3 < (n + 1) * (n + 1) + (n + 1) * (n + 1) * k3 := Nat.add_lt_add_right hj _
      _ = (n + 1) * (n + 1) * (k3 + 1) := by ring
      _ ≤ (n + 1) * (n + 1) * (n + 1) := Nat.mul_le_mul_left _ hk3
  rw [slot_flat V (n + 1) (n + 1) (fun j => f (j + (n + 1) * (n + 1) * k3)) hg k2 hk2, narrowLvl_eq, Nat.mul_one]
  refine packSum_congr _ _ fun k1 hk1 => ?_
  have hg1 : ∀ j, j < n + 1 → f (j + (n + 1) * k2 + (n + 1) * (n + 1) * k3) < 2 ^ V := by
    intro j hj
    refine hg (j + (n + 1) * k2) ?_
    calc j + (n + 1) * k2 < (n + 1) + (n + 1) * k2 := Nat.add_lt_add_right hj _
      _ = (n + 1) * (k2 + 1) := by ring
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ hk2
  rw [Nat.mul_one, slot_packSum V (n + 1) _ hg1 k1 hk1]
  exact e0 _

/-! ## The root -/

/-- The first homogeneous coordinates of the point of the box with the parameters `t`. -/
def tu (t1 t2 t3 : ℝ) : ℕ → ℝ := fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3)

/-- The second homogeneous coordinates of the point of the box with the parameters `t`. -/
def tv (t1 t2 t3 : ℝ) : ℕ → ℝ := fun a => if a = 0 then t1 else if a = 1 then t2 else t3

theorem Jv_t (n : ℕ) (t1 t2 t3 : ℝ) : Jv n (tu t1 t2 t3) (tv t1 t2 t3) = 1 := by
  unfold Jv tu tv
  simp

/-- The difference of the weighted sums of the coefficients and of the bias at a point of the box. -/
theorem root_phi (P : CAP.Bernstein.Params) (Pp : ℕ) (t1 t2 t3 x1 x2 x3 : ℝ)
    (e1 : (P.q1 : ℝ) * x1 = P.c1 + P.w1 * t1 - P.o1) (e2 : (P.q2 : ℝ) * x2 = P.c2 + P.w2 * t2 - P.o2)
    (e3 : (P.q3 : ℝ) * x3 = P.c3 + P.w3 * t3 - P.o3) :
    Phi (P.n + 1) (hwω P.n (subU P (tu t1 t2 t3) (tv t1 t2 t3)) (subV P (tu t1 t2 t3) (tv t1 t2 t3))) (slot P.V Pp)
        - Phi (P.n + 1) (hwω P.n (subU P (tu t1 t2 t3) (tv t1 t2 t3)) (subV P (tu t1 t2 t3) (tv t1 t2 t3)))
            (fun _ => 2 ^ (P.aH - 1))
      = (P.q1 : ℝ) ^ P.n * (P.q2 : ℝ) ^ P.n * (P.q3 : ℝ) ^ P.n * pEval P Pp x1 x2 x3 := by
  rw [Phi_data]
  have hU0 : subU P (tu t1 t2 t3) (tv t1 t2 t3) 0 = P.q1 := by simp [subU, tu, tv]
  have hU1 : subU P (tu t1 t2 t3) (tv t1 t2 t3) 1 = P.q2 := by simp [subU, tu, tv]
  have hU2 : subU P (tu t1 t2 t3) (tv t1 t2 t3) 2 = P.q3 := by simp [subU, tu, tv]
  have hV0 : subV P (tu t1 t2 t3) (tv t1 t2 t3) 0 = P.q1 * x1 := by
    rw [e1]
    simp [subV, tu, tv]
  have hV1 : subV P (tu t1 t2 t3) (tv t1 t2 t3) 1 = P.q2 * x2 := by
    rw [e2]
    simp [subV, tu, tv]
  have hV2 : subV P (tu t1 t2 t3) (tv t1 t2 t3) 2 = P.q3 * x3 := by
    rw [e3]
    simp [subV, tu, tv]
  rw [hU0, hU1, hU2, hV0, hV1, hV2]
  unfold pEval
  rw [mul_sum]
  refine sum_congr rfl fun k3 hk3 => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k2 hk2 => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k1 hk1 => ?_
  rw [hw_scale P.n k1 (Nat.lt_succ_iff.mp (mem_range.mp hk1)), hw_scale P.n k2 (Nat.lt_succ_iff.mp (mem_range.mp hk2)),
    hw_scale P.n k3 (Nat.lt_succ_iff.mp (mem_range.mp hk3))]
  ring

/-- **The root of one polynomial.** If the tests of the root are accepted, then `x` is the number of an array
that is at most `2 * At` times the binomial array, and at every point of the box `2 ^ r` times the weighted sum
of the array minus its offset `At` is at most a positive multiple of the polynomial (`neg = 0`), respectively of
its negative. -/
theorem stage_sound (Pw : CAP.Bernstein.Params) (neg Pp C At r Vt x : ℕ)
    (hfit : (2 * At + 1) * 2 ^ (3 * Pw.n) < 2 ^ (Vt - 1))
    (h : stageOk Pw neg Pp C At r Vt x = true) :
    ∃ f : ℕ → ℕ, x = packSum Vt ((Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1)) f ∧
      (∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) → f e ≤ 2 * At * cJ Pw.n e) ∧
      1 ≤ Pw.q1 ∧ 1 ≤ Pw.q2 ∧ 1 ≤ Pw.q3 ∧
      ∀ t1 t2 t3 x1 x2 x3 : ℝ, 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 → 0 ≤ t3 → t3 ≤ 1 →
        (Pw.q1 : ℝ) * x1 = Pw.c1 + Pw.w1 * t1 - Pw.o1 → (Pw.q2 : ℝ) * x2 = Pw.c2 + Pw.w2 * t2 - Pw.o2 →
        (Pw.q3 : ℝ) * x3 = Pw.c3 + Pw.w3 * t3 - Pw.o3 →
        (2 : ℝ) ^ r * (Phi (Pw.n + 1) (hwω Pw.n (tu t1 t2 t3) (tv t1 t2 t3)) f - At)
          ≤ (if neg = 0 then (1 : ℝ) else -1)
              * ((Pw.q1 : ℝ) ^ Pw.n * (Pw.q2 : ℝ) ^ Pw.n * (Pw.q3 : ℝ) ^ Pw.n * pEval Pw Pp x1 x2 x3) := by
  have h' : (rootOk Pw Pp && Nat.beq Pw.A (C + At <<< r)
      && (UniPos.geTest Pw.V ((Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1)) (wideX Pw neg Pp) (C * binomJ Pw)
        && (UniPos.geTest Pw.V ((Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1)) (2 * (At <<< r) * binomJ Pw)
            (wideX Pw neg Pp - C * binomJ Pw)
          && Nat.beq (narrow Pw.V Vt r Pw.n (wideX Pw neg Pp - C * binomJ Pw)) x))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨hroot, hA⟩, hge1, hge2, hnar⟩ := h'
  have hA' : Pw.A = C + At * 2 ^ r := by
    have := Nat.eq_of_beq_eq_true hA
    rwa [Nat.shiftLeft_eq] at this
  have hnar' := Nat.eq_of_beq_eq_true hnar
  rw [Nat.shiftLeft_eq] at hge2
  obtain ⟨⟨hV, hn, hfitw⟩, hq1, hq2, hq3, hd, hb, hgP, hgN⟩ := rootOk_eq Pw Pp hroot
  obtain ⟨bP, bN, ⟨hXP, hbP⟩, ⟨hXN, hbN⟩, hPhi⟩ := root_rep Pw Pp hV hq1 hq2 hq3 hd hb
  have hF := fits_eq Pw hfitw
  have hV2 : 2 ^ (Pw.V - 1) ≤ 2 ^ Pw.V := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hAJeq : ∀ c : ℕ, c * binomJ Pw
      = packSum Pw.V ((Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1)) (fun e => c * cJ Pw.n e) := fun c => by
    rw [binomJ_eq, ← packSum_mul]
  have hlt : ∀ c : ℕ, c ≤ 2 * Pw.A → ∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) →
      c * cJ Pw.n e < 2 ^ (Pw.V - 1) := by
    intro c hc e _
    calc c * cJ Pw.n e ≤ 2 * Pw.A * 2 ^ (3 * Pw.n) := Nat.mul_le_mul hc (cJ_le Pw.n e)
      _ ≤ (2 * Pw.A + Pw.th) * 2 ^ (3 * Pw.n) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ < 2 ^ (Pw.V - 1) := hF
  rw [hAJeq, hXP] at hgP
  rw [hAJeq, hXN] at hgN
  have gP := UniPos.geTest_sound Pw.V _ (fun e => Pw.A * cJ Pw.n e) bP hV (hlt Pw.A (by omega))
    (fun e he => lt_of_le_of_lt (hbP e he) hb) hgP
  have gN := UniPos.geTest_sound Pw.V _ (fun e => Pw.A * cJ Pw.n e) bN hV (hlt Pw.A (by omega))
    (fun e he => lt_of_le_of_lt (hbN e he) hb) hgN
  -- the wide array
  obtain ⟨p, q, hp, hq, hWX, hsign⟩ : ∃ p q : ℕ → ℕ,
      (∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) → p e ≤ Pw.A * cJ Pw.n e) ∧
      (∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) → q e ≤ Pw.A * cJ Pw.n e) ∧
      wideX Pw neg Pp = packSum Pw.V ((Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1))
        (fun e => p e + (Pw.A * cJ Pw.n e - q e)) ∧
      ∀ u v : ℕ → ℝ, Phi (Pw.n + 1) (hwω Pw.n u v) p - Phi (Pw.n + 1) (hwω Pw.n u v) q
        = (if neg = 0 then (1 : ℝ) else -1)
          * (Phi (Pw.n + 1) (hwω Pw.n u v) bP - Phi (Pw.n + 1) (hwω Pw.n u v) bN) := by
    cases neg with
    | zero =>
      refine ⟨bP, bN, gP, gN, ?_, fun u v => by simp⟩
      show rootP Pw Pp + (Pw.A * binomJ Pw - rootN Pw Pp) = _
      rw [hAJeq, hXP, hXN, packSum_sub Pw.V _ _ _ gN, ← packSum_add]
    | succ k =>
      refine ⟨bN, bP, gN, gP, ?_, fun u v => by simp⟩
      show rootN Pw Pp + (Pw.A * binomJ Pw - rootP Pw Pp) = _
      rw [hAJeq, hXP, hXN, packSum_sub Pw.V _ _ _ gP, ← packSum_add]
  have hfXle : ∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) →
      p e + (Pw.A * cJ Pw.n e - q e) ≤ 2 * Pw.A * cJ Pw.n e := by
    intro e he
    have a1 := hp e he
    have a2 : Pw.A * cJ Pw.n e - q e ≤ Pw.A * cJ Pw.n e := Nat.sub_le _ _
    have a3 : 2 * Pw.A * cJ Pw.n e = Pw.A * cJ Pw.n e + Pw.A * cJ Pw.n e := by ring
    omega
  -- the offset is lowered
  rw [hWX, hAJeq] at hge1
  have g1 := UniPos.geTest_sound Pw.V _ (fun e => p e + (Pw.A * cJ Pw.n e - q e)) (fun e => C * cJ Pw.n e) hV
    (fun e he => lt_of_le_of_lt (hfXle e he) (hlt (2 * Pw.A) le_rfl e he)) (hlt C (by omega)) hge1
  have hX1 : wideX Pw neg Pp - C * binomJ Pw = packSum Pw.V ((Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1))
      (fun e => p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e) := by
    rw [hWX, hAJeq, packSum_sub Pw.V _ _ _ g1]
  rw [hX1, hAJeq] at hge2
  have hf1lt : ∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) →
      p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e < 2 ^ (Pw.V - 1) := fun e he =>
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (hfXle e he) (hlt (2 * Pw.A) le_rfl e he))
  have g2 := UniPos.geTest_sound Pw.V _ (fun e => 2 * (At * 2 ^ r) * cJ Pw.n e)
    (fun e => p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e) hV (hlt (2 * (At * 2 ^ r)) (by omega)) hf1lt hge2
  -- the narrow form
  rw [hX1, narrow_rep Pw.V Vt r Pw.n _ (fun e he => lt_of_lt_of_le (hf1lt e he) hV2)] at hnar'
  have hdiv : ∀ e, e < (Pw.n + 1) * (Pw.n + 1) * (Pw.n + 1) →
      (p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e) / 2 ^ r ≤ 2 * At * cJ Pw.n e := by
    intro e he
    refine Nat.div_le_of_le_mul ?_
    calc p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e ≤ 2 * (At * 2 ^ r) * cJ Pw.n e := g2 e he
      _ = 2 ^ r * (2 * At * cJ Pw.n e) := by ring
  refine ⟨fun e => (p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e) / 2 ^ r, ?_, hdiv, hq1, hq2, hq3, ?_⟩
  · rw [← hnar']
    refine packSum_congr _ _ fun e he => ?_
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ent_lt Pw.n Vt At hfit _ hdiv e he)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  · intro t1 t2 t3 x1 x2 x3 h1 h1' h2 h2' h3 h3' e1 e2 e3
    have hu : ∀ a, 0 ≤ tu t1 t2 t3 a := by
      intro a
      unfold tu
      split_ifs <;> linarith
    have hv : ∀ a, 0 ≤ tv t1 t2 t3 a := by
      intro a
      unfold tv
      split_ifs <;> assumption
    have fl := phi_floor Pw.n r _ _ hu hv (fun e => p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e)
    have hJ := Jv_t Pw.n t1 t2 t3
    have s1 : Phi (Pw.n + 1) (hwω Pw.n (tu t1 t2 t3) (tv t1 t2 t3))
          (fun e => p e + (Pw.A * cJ Pw.n e - q e) - C * cJ Pw.n e)
        = Phi (Pw.n + 1) (hwω Pw.n (tu t1 t2 t3) (tv t1 t2 t3)) p
          + ((Pw.A : ℝ) - Phi (Pw.n + 1) (hwω Pw.n (tu t1 t2 t3) (tv t1 t2 t3)) q) - C := by
      rw [Phi_sub _ _ g1, Phi_add, Phi_sub _ _ hq, Phi_smul, Phi_smul, Phi_cJ', hJ, mul_one, mul_one]
    have s3 := hsign (tu t1 t2 t3) (tv t1 t2 t3)
    rw [hPhi, root_phi Pw Pp t1 t2 t3 x1 x2 x3 e1 e2 e3] at s3
    have hAr : (Pw.A : ℝ) = C + At * 2 ^ r := by exact_mod_cast hA'
    rw [s1] at fl
    linarith

/-- The two polynomials are given on the same box. -/
structure SameBox (P Q : CAP.Bernstein.Params) : Prop where
  n : Q.n = P.n
  c1 : Q.c1 = P.c1
  w1 : Q.w1 = P.w1
  o1 : Q.o1 = P.o1
  q1 : Q.q1 = P.q1
  c2 : Q.c2 = P.c2
  w2 : Q.w2 = P.w2
  o2 : Q.o2 = P.o2
  q2 : Q.q2 = P.q2
  c3 : Q.c3 = P.c3
  w3 : Q.w3 = P.w3
  o3 : Q.o3 = P.o3
  q3 : Q.q3 = P.q3

/-- **Soundness of the checker.** If the tests of the root are accepted for both polynomials and the statement
`Good` holds for the arrays of the root, then `h ≥ 0` at every point of the box at which `g ≥ 0`. -/
theorem pair_sound (Ph Pg : CAP.Bernstein.Params) (Pt : Params) (Pph Ppg Ch Cg rh rg xh xg : ℕ)
    (hnh : Ph.n = Pt.n) (hbox : SameBox Ph Pg) (hpre : Pre Pt)
    (hh : stageOk Ph 0 Pph Ch Pt.Ah rh Pt.V xh = true)
    (hg : stageOk Pg 1 Ppg Cg Pt.Ag rg Pt.V xg = true)
    (hgood : Good Pt xh xg) (x1 x2 x3 : ℝ)
    (h1 : ((Ph.c1 : ℝ) - Ph.o1) / Ph.q1 ≤ x1) (h1' : x1 ≤ ((Ph.c1 : ℝ) + Ph.w1 - Ph.o1) / Ph.q1)
    (h2 : ((Ph.c2 : ℝ) - Ph.o2) / Ph.q2 ≤ x2) (h2' : x2 ≤ ((Ph.c2 : ℝ) + Ph.w2 - Ph.o2) / Ph.q2)
    (h3 : ((Ph.c3 : ℝ) - Ph.o3) / Ph.q3 ≤ x3) (h3' : x3 ≤ ((Ph.c3 : ℝ) + Ph.w3 - Ph.o3) / Ph.q3)
    (hG : 0 ≤ pEval Pg Ppg x1 x2 x3) : 0 ≤ pEval Ph Pph x1 x2 x3 := by
  obtain ⟨hV, hn, hAh, hAg⟩ := hpre
  have hng : Pg.n = Pt.n := hbox.n.trans hnh
  obtain ⟨fh, hxh, hfh, hq1, hq2, hq3, Hh⟩ :=
    stage_sound Ph 0 Pph Ch Pt.Ah rh Pt.V xh (by rw [hnh]; exact hAh) hh
  obtain ⟨fg, hxg, hfg, gq1, gq2, gq3, Hg⟩ :=
    stage_sound Pg 1 Ppg Cg Pt.Ag rg Pt.V xg (by rw [hng]; exact hAg) hg
  obtain ⟨t1, t1a, t1b, e1⟩ := exists_t Ph.c1 Ph.w1 Ph.o1 Ph.q1 hq1 x1 h1 h1'
  obtain ⟨t2, t2a, t2b, e2⟩ := exists_t Ph.c2 Ph.w2 Ph.o2 Ph.q2 hq2 x2 h2 h2'
  obtain ⟨t3, t3a, t3b, e3⟩ := exists_t Ph.c3 Ph.w3 Ph.o3 Ph.q3 hq3 x3 h3 h3'
  have Hh' := Hh t1 t2 t3 x1 x2 x3 t1a t1b t2a t2b t3a t3b e1 e2 e3
  have Hg' := Hg t1 t2 t3 x1 x2 x3 t1a t1b t2a t2b t3a t3b
    (by rw [hbox.q1, hbox.c1, hbox.w1, hbox.o1]; exact e1) (by rw [hbox.q2, hbox.c2, hbox.w2, hbox.o2]; exact e2)
    (by rw [hbox.q3, hbox.c3, hbox.w3, hbox.o3]; exact e3)
  rw [hnh] at hxh hfh Hh'
  rw [hng] at hxg hfg Hg'
  have hu : ∀ a, 0 ≤ tu t1 t2 t3 a := by
    intro a
    unfold tu
    split_ifs <;> linarith
  have hv : ∀ a, 0 ≤ tv t1 t2 t3 a := by
    intro a
    unfold tv
    split_ifs <;> assumption
  have G := hgood fh fg hxh hxg hfh hfg (tu t1 t2 t3) (tv t1 t2 t3) hu hv
  rw [Jv_t, mul_one, mul_one] at G
  simp only [if_true, one_mul] at Hh'
  have hneg : (if (1 : ℕ) = 0 then (1 : ℝ) else -1) = -1 := by simp
  rw [hneg] at Hg'
  have hQh : (0 : ℝ) < (Ph.q1 : ℝ) ^ Pt.n * (Ph.q2 : ℝ) ^ Pt.n * (Ph.q3 : ℝ) ^ Pt.n := by
    have a1 : (0 : ℝ) < Ph.q1 := by exact_mod_cast hq1
    have a2 : (0 : ℝ) < Ph.q2 := by exact_mod_cast hq2
    have a3 : (0 : ℝ) < Ph.q3 := by exact_mod_cast hq3
    positivity
  have hQg : (0 : ℝ) < (Pg.q1 : ℝ) ^ Pt.n * (Pg.q2 : ℝ) ^ Pt.n * (Pg.q3 : ℝ) ^ Pt.n := by
    have a1 : (0 : ℝ) < Pg.q1 := by exact_mod_cast gq1
    have a2 : (0 : ℝ) < Pg.q2 := by exact_mod_cast gq2
    have a3 : (0 : ℝ) < Pg.q3 := by exact_mod_cast gq3
    positivity
  have hprem : Phi (Pt.n + 1) (hwω Pt.n (tu t1 t2 t3) (tv t1 t2 t3)) fg ≤ (Pt.Ag : ℝ) := by
    by_contra hc
    rw [not_le] at hc
    have hp : (0 : ℝ) < 2 ^ rg * (Phi (Pt.n + 1) (hwω Pt.n (tu t1 t2 t3) (tv t1 t2 t3)) fg - Pt.Ag) :=
      mul_pos (by positivity) (sub_pos.mpr hc)
    have := mul_nonneg hQg.le hG
    linarith
  have hc := G hprem
  have h0 : 0 ≤ (Ph.q1 : ℝ) ^ Pt.n * (Ph.q2 : ℝ) ^ Pt.n * (Ph.q3 : ℝ) ^ Pt.n * pEval Ph Pph x1 x2 x3 := by
    have hp : (0 : ℝ) ≤ 2 ^ rh * (Phi (Pt.n + 1) (hwω Pt.n (tu t1 t2 t3) (tv t1 t2 t3)) fh - Pt.Ah) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hc)
    linarith
  exact (mul_nonneg_iff_of_pos_left hQh).mp h0

end CAP.BernPair
