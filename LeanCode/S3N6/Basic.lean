module

public import S3N6.Statement
public import S3N6.Separation

/-!
# Six points on the three-sphere: energy, inner products, relabelling

The points of a configuration are six vectors of `E4 = EuclideanSpace ℝ (Fin 4)`; the energy is defined in
`S3N6/Statement.lean`. This file contains the elementary statements that the other files of the proof use.

* `ip`, `pot`: the inner products `ip x i j = ⟪x i, x j⟫` and the potential
  `pot t = 1 / (2 - 2 t)` as a function of the inner product; `energy_eq` and `sum_pairs` write the energy
  of points of the unit sphere as the sum of the fifteen values `pot (ip x i j)`, `i < j`.
* `energy_comp_perm`: the energy does not depend on the labelling of the points.
* `exists_min_pair`, `exists_perm_pair`: a pair with the smallest inner product, and a relabelling that
  moves a given pair to the labels `0` and `1`.
* `inner_comb`, `norm_sq_comb`: the inner product of two linear combinations of the six points in terms
  of the inner products (the quadratic form of the Gram matrix), written out.
* `pot_ge`: the Taylor expansion of the potential at a point `a` with the exact remainder
  `(t - a)² / (2 (1 - t) (1 - a)²)`, as a lower bound.
* `prod_bound`: `p q d ≥ -τ (p² + q²) / 2` for `|d| ≤ τ`.
-/

@[expose] public section

namespace S3N6

open Finset

/-- The inner product of two points of a configuration. -/
noncomputable def ip (x : Fin 6 → E4) (i j : Fin 6) : ℝ := inner ℝ (x i) (x j)

/-- The potential as a function of the inner product of two points of the unit sphere. -/
noncomputable def pot (t : ℝ) : ℝ := 1 / (2 - 2 * t)

theorem ip_comm (x : Fin 6 → E4) (i j : Fin 6) : ip x i j = ip x j i := real_inner_comm _ _

theorem ip_self {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (i : Fin 6) : ip x i i = 1 := by
  unfold ip
  rw [real_inner_self_eq_norm_sq, hu i]
  norm_num

theorem ip_ge {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (i j : Fin 6) : -1 ≤ ip x i j := by
  have h := (abs_le.mp (abs_real_inner_le_norm (x i) (x j))).1
  rw [hu i, hu j] at h
  unfold ip
  linarith

theorem ip_le {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (i j : Fin 6) : ip x i j ≤ 1 := by
  have h := (abs_le.mp (abs_real_inner_le_norm (x i) (x j))).2
  rw [hu i, hu j] at h
  unfold ip
  linarith

theorem ip_lt_one {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (hx : Function.Injective x) {i j : Fin 6}
    (hij : i ≠ j) : ip x i j < 1 :=
  (inner_lt_one_iff_real_of_norm_eq_one (hu i) (hu j)).mpr fun e => hij (hx e)

theorem norm_sub_sq_eq {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (i j : Fin 6) :
    ‖x i - x j‖ ^ 2 = 2 - 2 * ip x i j := by
  rw [norm_sub_sq_real, hu i, hu j]
  unfold ip
  ring

/-- The sum over the pairs `i < j` of six labels, written out. -/
theorem sum_pairs (F : Fin 6 → Fin 6 → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j
      = F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 2 3 + F 2 4 + F 2 5
        + F 3 4 + F 3 5 + F 4 5 := by
  simp only [Finset.sum_filter, Fin.sum_univ_six]
  simp
  ring

/-- The energy of six points of the unit sphere in terms of the inner products. -/
theorem energy_eq {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) :
    energy x = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pot (ip x i j) := by
  unfold energy pot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sub_sq_eq hu]

/-- The energy of six points of the unit sphere, written out. -/
theorem energy_eq' {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) :
    energy x = pot (ip x 0 1) + pot (ip x 0 2) + pot (ip x 0 3) + pot (ip x 0 4) + pot (ip x 0 5)
      + pot (ip x 1 2) + pot (ip x 1 3) + pot (ip x 1 4) + pot (ip x 1 5) + pot (ip x 2 3)
      + pot (ip x 2 4) + pot (ip x 2 5) + pot (ip x 3 4) + pot (ip x 3 5) + pot (ip x 4 5) := by
  rw [energy_eq hu, sum_pairs]

/-! ## The energy does not depend on the labelling -/

/-- A symmetric function of two labels that vanishes on the diagonal: the sum over all ordered pairs is
twice the sum over the pairs `i < j`. -/
theorem sum_all_eq (F : Fin 6 → Fin 6 → ℝ) (hsym : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
  have split : ∀ i : Fin 6, ∑ j, F i j
      = ∑ j ∈ univ.filter (fun j => i < j), F i j + ∑ j ∈ univ.filter (fun j => j < i), F i j := by
    intro i
    have h1 := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin 6)) (fun j => i < j) (fun j => F i j)
    have hset : univ.filter (fun j => ¬ i < j) = insert i (univ.filter (fun j => j < i)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
      constructor
      · intro h
        rcases lt_or_eq_of_le h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact le_of_eq h
        · exact le_of_lt h
    have h2 : ∑ j ∈ univ.filter (fun j => ¬ i < j), F i j = ∑ j ∈ univ.filter (fun j => j < i), F i j := by
      rw [hset, Finset.sum_insert (by simp), hd, zero_add]
    rw [← h1, h2]
  have swap : ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j
      = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
    rw [Finset.sum_comm' (s' := fun j => univ.filter (fun i => j < i)) (t' := univ)]
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsym b a
    · intro a b
      simp
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, swap]
  ring

theorem energy_eq_half (x : Fin 6 → E4) : energy x = 1 / 2 * ∑ i, ∑ j, 1 / ‖x i - x j‖ ^ 2 := by
  rw [sum_all_eq (fun i j => 1 / ‖x i - x j‖ ^ 2) (fun i j => by rw [norm_sub_rev]) (fun i => by simp)]
  unfold energy
  ring

/-- **The energy does not depend on the labelling of the points.** -/
theorem energy_comp_perm (x : Fin 6 → E4) (σ : Equiv.Perm (Fin 6)) : energy (x ∘ σ) = energy x := by
  rw [energy_eq_half, energy_eq_half]
  congr 1
  calc ∑ i, ∑ j, 1 / ‖x (σ i) - x (σ j)‖ ^ 2
      = ∑ i, ∑ j, 1 / ‖x (σ i) - x j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => 1 / ‖x (σ i) - x j‖ ^ 2)
    _ = ∑ i, ∑ j, 1 / ‖x i - x j‖ ^ 2 := Equiv.sum_comp σ (fun i => ∑ j, 1 / ‖x i - x j‖ ^ 2)

/-- The energy does not change under a linear isometry. -/
theorem energy_isometry (x : Fin 6 → E4) (U : E4 ≃ₗᵢ[ℝ] E4) : energy (fun i => U (x i)) = energy x := by
  unfold energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-! ## Pairs and relabellings -/

/-- A pair of distinct labels whose inner product is minimal. -/
theorem exists_min_pair (x : Fin 6 → E4) :
    ∃ p q : Fin 6, p ≠ q ∧ ∀ i j : Fin 6, i ≠ j → ip x p q ≤ ip x i j := by
  have hne : ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 ≠ p.2).Nonempty :=
    ⟨(0, 1), by simp⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : Fin 6 × Fin 6 => ip x p.1 p.2) hne
  simp only [mem_filter, mem_univ, true_and] at hp
  exact ⟨p.1, p.2, hp, fun i j hij => hmin (i, j) (by simp [hij])⟩

/-- A relabelling that moves a given pair of labels to the labels `0` and `1`. -/
theorem exists_perm_pair {p q : Fin 6} (h : p ≠ q) : ∃ σ : Equiv.Perm (Fin 6), σ 0 = p ∧ σ 1 = q := by
  have hq : Equiv.swap 0 p q ≠ 0 := by
    intro e
    have e2 := congrArg (Equiv.swap 0 p) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at e2
    exact h e2.symm
  refine ⟨Equiv.swap 0 p * Equiv.swap 1 (Equiv.swap 0 p q), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hq),
      Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- A symmetric statement on pairs of labels follows from its instances for `i ≤ j`. -/
theorem forall_pairs {P : Fin 6 → Fin 6 → Prop} (hsym : ∀ i j, P i j → P j i) (hd : ∀ i, P i i)
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5) (h12 : P 1 2) (h13 : P 1 3)
    (h14 : P 1 4) (h15 : P 1 5) (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5) (h34 : P 3 4) (h35 : P 3 5)
    (h45 : P 4 5) : ∀ i j, P i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hd _ | assumption | (apply hsym; assumption)

/-- A vector whose inner product with itself is `1` has norm `1`. -/
theorem norm_eq_one_of_inner {v : E4} (h : inner ℝ v v = (1 : ℝ)) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  have h1 : (‖v‖ - 1) * (‖v‖ + 1) = 0 := by
    ring_nf
    linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith [norm_nonneg v]

/-! ## The quadratic form of the Gram matrix -/

/-- The inner product of two linear combinations of six points of the unit sphere, written out. -/
theorem inner_comb {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) :
    inner ℝ (a0 • x 0 + a1 • x 1 + a2 • x 2 + a3 • x 3 + a4 • x 4 + a5 • x 5)
        (b0 • x 0 + b1 • x 1 + b2 • x 2 + b3 • x 3 + b4 • x 4 + b5 • x 5)
      = a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5
        + (a0 * b1 + a1 * b0) * ip x 0 1 + (a0 * b2 + a2 * b0) * ip x 0 2 + (a0 * b3 + a3 * b0) * ip x 0 3
        + (a0 * b4 + a4 * b0) * ip x 0 4 + (a0 * b5 + a5 * b0) * ip x 0 5 + (a1 * b2 + a2 * b1) * ip x 1 2
        + (a1 * b3 + a3 * b1) * ip x 1 3 + (a1 * b4 + a4 * b1) * ip x 1 4 + (a1 * b5 + a5 * b1) * ip x 1 5
        + (a2 * b3 + a3 * b2) * ip x 2 3 + (a2 * b4 + a4 * b2) * ip x 2 4 + (a2 * b5 + a5 * b2) * ip x 2 5
        + (a3 * b4 + a4 * b3) * ip x 3 4 + (a3 * b5 + a5 * b3) * ip x 3 5 + (a4 * b5 + a5 * b4) * ip x 4 5 := by
  have h0 : inner ℝ (x 0) (x 0) = (1 : ℝ) := ip_self hu 0
  have h1 : inner ℝ (x 1) (x 1) = (1 : ℝ) := ip_self hu 1
  have h2 : inner ℝ (x 2) (x 2) = (1 : ℝ) := ip_self hu 2
  have h3 : inner ℝ (x 3) (x 3) = (1 : ℝ) := ip_self hu 3
  have h4 : inner ℝ (x 4) (x 4) = (1 : ℝ) := ip_self hu 4
  have h5 : inner ℝ (x 5) (x 5) = (1 : ℝ) := ip_self hu 5
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ip]
  rw [real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
    real_inner_comm (x 0) (x 4), real_inner_comm (x 0) (x 5), real_inner_comm (x 1) (x 2),
    real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 4), real_inner_comm (x 1) (x 5),
    real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 4), real_inner_comm (x 2) (x 5),
    real_inner_comm (x 3) (x 4), real_inner_comm (x 3) (x 5), real_inner_comm (x 4) (x 5),
    h0, h1, h2, h3, h4, h5]
  ring

/-- The square of the norm of a linear combination of six points of the unit sphere, written out. -/
theorem norm_sq_comb {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (a0 a1 a2 a3 a4 a5 : ℝ) :
    ‖a0 • x 0 + a1 • x 1 + a2 • x 2 + a3 • x 3 + a4 • x 4 + a5 • x 5‖ ^ 2
      = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2
        + 2 * (a0 * a1 * ip x 0 1 + a0 * a2 * ip x 0 2 + a0 * a3 * ip x 0 3 + a0 * a4 * ip x 0 4
          + a0 * a5 * ip x 0 5 + a1 * a2 * ip x 1 2 + a1 * a3 * ip x 1 3 + a1 * a4 * ip x 1 4
          + a1 * a5 * ip x 1 5 + a2 * a3 * ip x 2 3 + a2 * a4 * ip x 2 4 + a2 * a5 * ip x 2 5
          + a3 * a4 * ip x 3 4 + a3 * a5 * ip x 3 5 + a4 * a5 * ip x 4 5) := by
  rw [← real_inner_self_eq_norm_sq, inner_comb hu]
  ring

/-! ## The potential -/

/-- **The Taylor expansion of the potential with the exact remainder, as a lower bound.** For `a, t < 1`
one has `pot t = pot a + (t - a) / (2 (1 - a)²) + (t - a)² / (2 (1 - t) (1 - a)²)`; so if
`κ · 2 (1 - t) (1 - a)² ≤ 1`, then the quadratic term is at least `κ (t - a)²`. -/
theorem pot_ge {a t κ : ℝ} (ha : a < 1) (ht : t < 1) (hκ : κ * (2 * (1 - t) * (1 - a) ^ 2) ≤ 1) :
    1 / (2 - 2 * a) + (t - a) / (2 * (1 - a) ^ 2) + κ * (t - a) ^ 2 ≤ pot t := by
  have h1 : (0 : ℝ) < 1 - a := by linarith
  have h2 : (0 : ℝ) < 1 - t := by linarith
  have h3 : (0 : ℝ) < 2 * (1 - t) * (1 - a) ^ 2 := by positivity
  have e : pot t = 1 / (2 - 2 * a) + (t - a) / (2 * (1 - a) ^ 2)
      + (t - a) ^ 2 / (2 * (1 - t) * (1 - a) ^ 2) := by
    unfold pot
    have h4 : (2 : ℝ) - 2 * t ≠ 0 := by linarith
    have h5 : (2 : ℝ) - 2 * a ≠ 0 := by linarith
    have h6 : (1 : ℝ) - a ≠ 0 := h1.ne'
    have h7 : (1 : ℝ) - t ≠ 0 := h2.ne'
    field_simp
    ring
  have h8 : κ * (t - a) ^ 2 ≤ (t - a) ^ 2 / (2 * (1 - t) * (1 - a) ^ 2) := by
    rw [le_div_iff₀ h3]
    nlinarith [sq_nonneg (t - a)]
  linarith

/-- A product with a small factor. -/
theorem prod_bound {p q d τ : ℝ} (h : |d| ≤ τ) : -(τ * (p ^ 2 + q ^ 2) / 2) ≤ p * q * d := by
  have hτ : 0 ≤ τ := le_trans (abs_nonneg d) h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases le_total 0 (p * q) with h0 | h0
  · have h3 : p * q * -τ ≤ p * q * d := mul_le_mul_of_nonneg_left h1 h0
    nlinarith [mul_nonneg hτ (sq_nonneg (p - q))]
  · have h3 : p * q * τ ≤ p * q * d := mul_le_mul_of_nonpos_left h2 h0
    nlinarith [mul_nonneg hτ (sq_nonneg (p + q))]

/-! ## The quadratic form of a symmetric matrix with unit diagonal -/

/-- The quadratic form `∑ i j, a i a j T i j` of a symmetric matrix `T` with unit diagonal, written out
with the entries `T i j`, `i < j`. For `T = ip x` it is the square of the norm of `∑ i, a i • x i`. -/
def Q6 (T : Fin 6 → Fin 6 → ℝ) (a0 a1 a2 a3 a4 a5 : ℝ) : ℝ :=
  a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2
    + 2 * (a0 * a1 * T 0 1 + a0 * a2 * T 0 2 + a0 * a3 * T 0 3 + a0 * a4 * T 0 4 + a0 * a5 * T 0 5
        + a1 * a2 * T 1 2 + a1 * a3 * T 1 3 + a1 * a4 * T 1 4 + a1 * a5 * T 1 5 + a2 * a3 * T 2 3
        + a2 * a4 * T 2 4 + a2 * a5 * T 2 5 + a3 * a4 * T 3 4 + a3 * a5 * T 3 5 + a4 * a5 * T 4 5)

/-- The bilinear form `∑ i j, a i b j T i j` of a symmetric matrix `T` with unit diagonal, written out. -/
def B6 (T : Fin 6 → Fin 6 → ℝ) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) : ℝ :=
  a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5
    + (a0 * b1 + a1 * b0) * T 0 1 + (a0 * b2 + a2 * b0) * T 0 2 + (a0 * b3 + a3 * b0) * T 0 3
    + (a0 * b4 + a4 * b0) * T 0 4 + (a0 * b5 + a5 * b0) * T 0 5 + (a1 * b2 + a2 * b1) * T 1 2
    + (a1 * b3 + a3 * b1) * T 1 3 + (a1 * b4 + a4 * b1) * T 1 4 + (a1 * b5 + a5 * b1) * T 1 5
    + (a2 * b3 + a3 * b2) * T 2 3 + (a2 * b4 + a4 * b2) * T 2 4 + (a2 * b5 + a5 * b2) * T 2 5
    + (a3 * b4 + a4 * b3) * T 3 4 + (a3 * b5 + a5 * b3) * T 3 5 + (a4 * b5 + a5 * b4) * T 4 5

theorem norm_sq_eq_Q6 {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (a0 a1 a2 a3 a4 a5 : ℝ) :
    ‖a0 • x 0 + a1 • x 1 + a2 • x 2 + a3 • x 3 + a4 • x 4 + a5 • x 5‖ ^ 2 = Q6 (ip x) a0 a1 a2 a3 a4 a5 :=
  norm_sq_comb hu a0 a1 a2 a3 a4 a5

theorem inner_eq_B6 {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) :
    inner ℝ (a0 • x 0 + a1 • x 1 + a2 • x 2 + a3 • x 3 + a4 • x 4 + a5 • x 5)
        (b0 • x 0 + b1 • x 1 + b2 • x 2 + b3 • x 3 + b4 • x 4 + b5 • x 5)
      = B6 (ip x) a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 :=
  inner_comb hu a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5

theorem Q6_nonneg {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (a0 a1 a2 a3 a4 a5 : ℝ) :
    0 ≤ Q6 (ip x) a0 a1 a2 a3 a4 a5 := by
  rw [← norm_sq_eq_Q6 hu]
  positivity

/-- **A perturbation with a small sum of squares.** If the sum of the squares of fifteen numbers `d i j`,
`i < j`, is at most `ν² / 2`, then `2 ∑ i < j, g i g j d i j ≥ -ν ∑ i, (g i)²` (the bound of the spectral
norm by the Frobenius norm). -/
theorem frob_bound {g0 g1 g2 g3 g4 g5 d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 ν : ℝ} (hν : 0 < ν)
    (hS : d01 ^ 2 + d02 ^ 2 + d03 ^ 2 + d04 ^ 2 + d05 ^ 2 + d12 ^ 2 + d13 ^ 2 + d14 ^ 2 + d15 ^ 2 + d23 ^ 2
        + d24 ^ 2 + d25 ^ 2 + d34 ^ 2 + d35 ^ 2 + d45 ^ 2 ≤ ν ^ 2 / 2) :
    -(ν * (g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2 + g4 ^ 2 + g5 ^ 2))
      ≤ 2 * (g0 * g1 * d01 + g0 * g2 * d02 + g0 * g3 * d03 + g0 * g4 * d04 + g0 * g5 * d05 + g1 * g2 * d12
          + g1 * g3 * d13 + g1 * g4 * d14 + g1 * g5 * d15 + g2 * g3 * d23 + g2 * g4 * d24 + g2 * g5 * d25
          + g3 * g4 * d34 + g3 * g5 * d35 + g4 * g5 * d45) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2 + g4 ^ 2 + g5 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = g0 * g1 * d01 + g0 * g2 * d02 + g0 * g3 * d03 + g0 * g4 * d04 + g0 * g5 * d05 + g1 * g2 * d12
        + g1 * g3 * d13 + g1 * g4 * d14 + g1 * g5 * d15 + g2 * g3 * d23 + g2 * g4 * d24 + g2 * g5 * d25
        + g3 * g4 * d34 + g3 * g5 * d35 + g4 * g5 * d45 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (g0 * g1) ^ 2 + (g0 * g2) ^ 2 + (g0 * g3) ^ 2 + (g0 * g4) ^ 2 + (g0 * g5) ^ 2 + (g1 * g2) ^ 2
        + (g1 * g3) ^ 2 + (g1 * g4) ^ 2 + (g1 * g5) ^ 2 + (g2 * g3) ^ 2 + (g2 * g4) ^ 2 + (g2 * g5) ^ 2
        + (g3 * g4) ^ 2 + (g3 * g5) ^ 2 + (g4 * g5) ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS'⟩ : ∃ S : ℝ, S = d01 ^ 2 + d02 ^ 2 + d03 ^ 2 + d04 ^ 2 + d05 ^ 2 + d12 ^ 2 + d13 ^ 2 + d14 ^ 2 + d15 ^ 2 + d23 ^ 2
        + d24 ^ 2 + d25 ^ 2 + d34 ^ 2 + d35 ^ 2 + d45 ^ 2 := ⟨_, rfl⟩
  rw [← hN, ← hY]
  rw [← hS'] at hS
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  have h1 : 0 ≤ ν ^ 2 * P + 2 * ν * N * Y + N ^ 2 * S := by
    have e : ν ^ 2 * P + 2 * ν * N * Y + N ^ 2 * S
        = (ν * (g0 * g1) + N * d01) ^ 2 + (ν * (g0 * g2) + N * d02) ^ 2 + (ν * (g0 * g3) + N * d03) ^ 2
          + (ν * (g0 * g4) + N * d04) ^ 2 + (ν * (g0 * g5) + N * d05) ^ 2 + (ν * (g1 * g2) + N * d12) ^ 2
          + (ν * (g1 * g3) + N * d13) ^ 2 + (ν * (g1 * g4) + N * d14) ^ 2 + (ν * (g1 * g5) + N * d15) ^ 2
          + (ν * (g2 * g3) + N * d23) ^ 2 + (ν * (g2 * g4) + N * d24) ^ 2 + (ν * (g2 * g5) + N * d25) ^ 2
          + (ν * (g3 * g4) + N * d34) ^ 2 + (ν * (g3 * g5) + N * d35) ^ 2 + (ν * (g4 * g5) + N * d45) ^ 2 := by
      rw [hP, hY, hS']
      ring
    rw [e]
    positivity
  have h2 : 2 * P ≤ N ^ 2 := by
    have e : N ^ 2 - 2 * P = g0 ^ 4 + g1 ^ 4 + g2 ^ 4 + g3 ^ 4 + g4 ^ 4 + g5 ^ 4 := by
      rw [hN, hP]
      ring
    have h : 0 ≤ g0 ^ 4 + g1 ^ 4 + g2 ^ 4 + g3 ^ 4 + g4 ^ 4 + g5 ^ 4 := by positivity
    linarith only [e, h]
  have h3 : N ^ 2 * S ≤ N ^ 2 * (ν ^ 2 / 2) := mul_le_mul_of_nonneg_left hS (sq_nonneg N)
  have h5 : ν ^ 2 * (2 * P) ≤ ν ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ν)
  have h4 : 0 ≤ ν * N * (ν * N + 2 * Y) := by linarith only [h1, h3, h5]
  rcases hN0.lt_or_eq with hpos | hzero
  · have h6 : 0 ≤ ν * N + 2 * Y := nonneg_of_mul_nonneg_right h4 (mul_pos hν hpos)
    linarith only [h6]
  · have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy => pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
    have hsum : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2 + g4 ^ 2 + g5 ^ 2 = 0 := by rw [← hN]; exact hzero.symm
    have q0 := sq_nonneg g0
    have q1 := sq_nonneg g1
    have q2 := sq_nonneg g2
    have q3 := sq_nonneg g3
    have q4 := sq_nonneg g4
    have q5 := sq_nonneg g5
    have hg0 : g0 = 0 := z g0 (by linarith only [hsum, q0, q1, q2, q3, q4, q5])
    have hg1 : g1 = 0 := z g1 (by linarith only [hsum, q0, q1, q2, q3, q4, q5])
    have hg2 : g2 = 0 := z g2 (by linarith only [hsum, q0, q1, q2, q3, q4, q5])
    have hg3 : g3 = 0 := z g3 (by linarith only [hsum, q0, q1, q2, q3, q4, q5])
    have hg4 : g4 = 0 := z g4 (by linarith only [hsum, q0, q1, q2, q3, q4, q5])
    have hg5 : g5 = 0 := z g5 (by linarith only [hsum, q0, q1, q2, q3, q4, q5])
    rw [hY, ← hzero, hg0, hg1, hg2, hg3, hg4, hg5]
    simp

/-- info: 'S3N6.energy_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms energy_comp_perm

end S3N6
