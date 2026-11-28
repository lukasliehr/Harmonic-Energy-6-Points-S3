module

public import S3N6.Configs
public import S3N6.Graph

/-!
# The theorem for six points, from the statements of the certificates

The computational part of the proof consists of the separation certificate (`S3N6/Separation.lean`), of the
table of the graph lemma, and of six certificates for the cells of the configuration space. A cell is given
by the smallest inner product `m` of two points; after a relabelling this is the inner product of the
points `0` and `1`. The statements of the six certificates are the propositions

* `CellI`: if all inner products lie in `[-7 / 10, 17 / 50]`, then the energy exceeds
  `13 / 2 - 1 / 400000` plus `1 / 201` times the sum of `t² (2 t + 1)²` over the inner products `t`;
* `CellII lo hi`, for the four intervals `[lo, hi]` between `-99 / 100` and `-7 / 10`: if `m` lies in
  `[lo, hi]` and all inner products are at most `17 / 50`, then the energy exceeds `13 / 2`;
* `CellIII`: if `m ≤ -99 / 100` and all inner products are at most `17 / 50`, then the energy exceeds
  `13 / 2 - 1 / 13000` plus `1 / 21` times `(m + 1) + ∑ t² + ∑ (t + 1 / 3)²`, where the first sum runs over
  the pairs of one of the points `0, 1` and one other point, and the second over the pairs of the points
  `2, …, 5`.

`harmonic6_of_cells` proves the theorem `Harmonic6` from these propositions and from the check of the graph
lemma. Let `x` be a configuration with energy at most `13 / 2`.

* All inner products are below `17 / 50` (`separation`).
* In a cell II the energy would exceed `13 / 2`.
* In cell III the sum of the squares of the deviations from the configuration A is at most `21 / 13000`, so
  the local theorem at A applies: the energy is `13 / 2` and `x` is congruent to A (`caseIII`).
* In cell I every inner product `t` satisfies `t² (2 t + 1)² ≤ 201 / 400000`, so it lies within `1 / 40` of
  `0` or of `-1 / 2` (`dich`). By the graph lemma the pairs with inner product near `-1 / 2` form two
  triangles, and the local theorem at B applies: the energy is `13 / 2` and `x` is congruent to B (`caseI`).

The propositions are proved in `Certificates/Theorem/N6A.lean` from the theorems of the certificates.
-/

@[expose] public section

namespace S3N6

open Finset

/-- The penalty of cell I: the sum of `t² (2 t + 1)²` over the inner products. -/
noncomputable def penI (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  T 0 1 ^ 2 * (2 * T 0 1 + 1) ^ 2 + T 0 2 ^ 2 * (2 * T 0 2 + 1) ^ 2 + T 0 3 ^ 2 * (2 * T 0 3 + 1) ^ 2
    + T 0 4 ^ 2 * (2 * T 0 4 + 1) ^ 2 + T 0 5 ^ 2 * (2 * T 0 5 + 1) ^ 2 + T 1 2 ^ 2 * (2 * T 1 2 + 1) ^ 2
    + T 1 3 ^ 2 * (2 * T 1 3 + 1) ^ 2 + T 1 4 ^ 2 * (2 * T 1 4 + 1) ^ 2 + T 1 5 ^ 2 * (2 * T 1 5 + 1) ^ 2
    + T 2 3 ^ 2 * (2 * T 2 3 + 1) ^ 2 + T 2 4 ^ 2 * (2 * T 2 4 + 1) ^ 2 + T 2 5 ^ 2 * (2 * T 2 5 + 1) ^ 2
    + T 3 4 ^ 2 * (2 * T 3 4 + 1) ^ 2 + T 3 5 ^ 2 * (2 * T 3 5 + 1) ^ 2 + T 4 5 ^ 2 * (2 * T 4 5 + 1) ^ 2

/-- The statement of the certificate of cell I. -/
def CellI : Prop :=
  ∀ x : Fin 6 → E4, (∀ i, ‖x i‖ = 1) →
    (∀ i j : Fin 6, i ≠ j → -7 / 10 ≤ ip x i j ∧ ip x i j ≤ 17 / 50) →
    13 / 2 - 1 / 400000 + 1 / 201 * penI (ip x) < energy x

/-- The statement of the certificate of a cell II: the smallest inner product lies in `[lo, hi]`. -/
def CellII (lo hi : ℝ) : Prop :=
  ∀ x : Fin 6 → E4, (∀ i, ‖x i‖ = 1) → lo ≤ ip x 0 1 → ip x 0 1 ≤ hi →
    (∀ i j : Fin 6, i ≠ j → lo ≤ ip x i j ∧ ip x i j ≤ 17 / 50) → 13 / 2 < energy x

/-- The statement of the certificate of cell III. -/
def CellIII : Prop :=
  ∀ x : Fin 6 → E4, (∀ i, ‖x i‖ = 1) → ip x 0 1 ≤ -99 / 100 →
    (∀ i j : Fin 6, i ≠ j → ip x i j ≤ 17 / 50) →
    13 / 2 - 1 / 13000 + 1 / 21 * ((ip x 0 1 + 1) + cA (ip x) + rA (ip x)) < energy x

/-- A number `t` with `t² (2 t + 1)² ≤ 201 / 400000` lies within `1 / 40` of `0` or of `-1 / 2`. -/
theorem dich {t : ℝ} (h : t ^ 2 * (2 * t + 1) ^ 2 ≤ 201 / 400000) :
    |t| ≤ 1 / 40 ∨ |t + 1 / 2| ≤ 1 / 40 := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  rw [abs_le, not_and_or, not_le, not_le] at h1 h2
  have e : t ^ 2 * (2 * t + 1) ^ 2 = (t * (2 * t + 1)) ^ 2 := by ring
  rw [e] at h
  have key : (19 / 800 : ℝ) ^ 2 ≤ (t * (2 * t + 1)) ^ 2 := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · have h3 : (0 : ℝ) < (-(t + 21 / 40)) * (-(t - 1 / 40)) := mul_pos (by linarith) (by linarith)
        have h4 : (19 / 800 : ℝ) ≤ t * (2 * t + 1) := by nlinarith only [h3]
        exact pow_le_pow_left₀ (by norm_num) h4 2
      · have h3 : (0 : ℝ) < (-(t + 1 / 40)) * (t + 19 / 40) := mul_pos (by linarith) (by linarith)
        have h4 : (19 / 800 : ℝ) ≤ -(t * (2 * t + 1)) := by nlinarith only [h3]
        have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 800) h4 2
        rwa [neg_sq] at h5
    · have h3 : (0 : ℝ) < (t + 21 / 40) * (t - 1 / 40) := mul_pos (by linarith) (by linarith)
      have h4 : (19 / 800 : ℝ) ≤ t * (2 * t + 1) := by nlinarith only [h3]
      exact pow_le_pow_left₀ (by norm_num) h4 2
  norm_num at key
  linarith

/-- Every term of the penalty of cell I is at most the penalty. -/
theorem penI_terms {T : Fin 6 → Fin 6 → ℝ} {c : ℝ} (h : penI T ≤ c) :
    T 0 1 ^ 2 * (2 * T 0 1 + 1) ^ 2 ≤ c
      ∧ T 0 2 ^ 2 * (2 * T 0 2 + 1) ^ 2 ≤ c
      ∧ T 0 3 ^ 2 * (2 * T 0 3 + 1) ^ 2 ≤ c
      ∧ T 0 4 ^ 2 * (2 * T 0 4 + 1) ^ 2 ≤ c
      ∧ T 0 5 ^ 2 * (2 * T 0 5 + 1) ^ 2 ≤ c
      ∧ T 1 2 ^ 2 * (2 * T 1 2 + 1) ^ 2 ≤ c
      ∧ T 1 3 ^ 2 * (2 * T 1 3 + 1) ^ 2 ≤ c
      ∧ T 1 4 ^ 2 * (2 * T 1 4 + 1) ^ 2 ≤ c
      ∧ T 1 5 ^ 2 * (2 * T 1 5 + 1) ^ 2 ≤ c
      ∧ T 2 3 ^ 2 * (2 * T 2 3 + 1) ^ 2 ≤ c
      ∧ T 2 4 ^ 2 * (2 * T 2 4 + 1) ^ 2 ≤ c
      ∧ T 2 5 ^ 2 * (2 * T 2 5 + 1) ^ 2 ≤ c
      ∧ T 3 4 ^ 2 * (2 * T 3 4 + 1) ^ 2 ≤ c
      ∧ T 3 5 ^ 2 * (2 * T 3 5 + 1) ^ 2 ≤ c
      ∧ T 4 5 ^ 2 * (2 * T 4 5 + 1) ^ 2 ≤ c := by
  unfold penI at h
  have q01 : 0 ≤ T 0 1 ^ 2 * (2 * T 0 1 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q02 : 0 ≤ T 0 2 ^ 2 * (2 * T 0 2 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q03 : 0 ≤ T 0 3 ^ 2 * (2 * T 0 3 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q04 : 0 ≤ T 0 4 ^ 2 * (2 * T 0 4 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q05 : 0 ≤ T 0 5 ^ 2 * (2 * T 0 5 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q12 : 0 ≤ T 1 2 ^ 2 * (2 * T 1 2 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q13 : 0 ≤ T 1 3 ^ 2 * (2 * T 1 3 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q14 : 0 ≤ T 1 4 ^ 2 * (2 * T 1 4 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q15 : 0 ≤ T 1 5 ^ 2 * (2 * T 1 5 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q23 : 0 ≤ T 2 3 ^ 2 * (2 * T 2 3 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q24 : 0 ≤ T 2 4 ^ 2 * (2 * T 2 4 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q25 : 0 ≤ T 2 5 ^ 2 * (2 * T 2 5 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q34 : 0 ≤ T 3 4 ^ 2 * (2 * T 3 4 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q35 : 0 ≤ T 3 5 ^ 2 * (2 * T 3 5 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q45 : 0 ≤ T 4 5 ^ 2 * (2 * T 4 5 + 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]

/-- The configuration `x` is a copy of `c` if a linear isometry maps `c` to a relabelling of `x`. -/
theorem congruent_of_perm {x c : Fin 6 → E4} (σ : Equiv.Perm (Fin 6)) (U : E4 ≃ₗᵢ[ℝ] E4)
    (h : ∀ i, U (c i) = x (σ i)) : Congruent x c :=
  ⟨U, σ.symm, fun k => by
    have h1 := h (σ.symm k)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm⟩

/-- **Cell III**: a configuration with energy at most `13 / 2` whose points `0` and `1` are almost antipodal
is a copy of the configuration A. -/
theorem caseIII (hIII : CellIII) {y : Fin 6 → E4} (hu : ∀ i, ‖y i‖ = 1) (hE : energy y ≤ 13 / 2)
    (hm : ip y 0 1 ≤ -99 / 100) (hT : ∀ i j : Fin 6, i ≠ j → ip y i j ≤ 17 / 50) :
    energy y = 13 / 2 ∧ ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i, U (confA i) = y i := by
  have h1 := hIII y hu hm hT
  have h0 : 0 ≤ ip y 0 1 + 1 := by linarith [ip_ge hu 0 1]
  have hc := cA_nonneg (ip y)
  have hr := rA_nonneg (ip y)
  have hpn := pA_nonneg (ip y)
  have hp : pA (ip y) ≤ ip y 0 1 + 1 := by
    unfold pA
    nlinarith only [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - (ip y 0 1 + 1))]
  have hdev : devA (ip y) ≤ 9 / 5000 := by
    unfold devA
    linarith
  have hloc := local_A hu (nearA_of h0 hdev)
  have hd0 : 0 ≤ devA (ip y) := by
    unfold devA
    linarith
  exact ⟨by linarith, congruent_A_of_dev hu (by linarith)⟩

/-- **Cell I**: a configuration with energy at most `13 / 2` whose inner products are at least `-7 / 10` is,
after a relabelling, a copy of the configuration B. -/
theorem caseI {table : ℕ} (hG : Graph.graphOk table = true) (hI : CellI) {y : Fin 6 → E4}
    (hu : ∀ i, ‖y i‖ = 1) (hE : energy y ≤ 13 / 2) (hlo : ∀ i j : Fin 6, i ≠ j → -7 / 10 ≤ ip y i j)
    (hT : ∀ i j : Fin 6, i ≠ j → ip y i j ≤ 17 / 50) :
    energy y = 13 / 2 ∧ ∃ (τ : Equiv.Perm (Fin 6)) (U : E4 ≃ₗᵢ[ℝ] E4), ∀ i, U (confB i) = y (τ i) := by
  have h1 := hI y hu (fun i j hij => ⟨hlo i j hij, hT i j hij⟩)
  have hpen : penI (ip y) ≤ 201 / 400000 := by linarith
  obtain ⟨t01, t02, t03, t04, t05, t12, t13, t14, t15, t23, t24, t25, t34, t35, t45⟩ := penI_terms hpen
  have hd : ∀ i j : Fin 6, i ≠ j → |ip y i j| ≤ 1 / 40 ∨ |ip y i j + 1 / 2| ≤ 1 / 40 := by
    refine forall_pairs (P := fun i j => i ≠ j → |ip y i j| ≤ 1 / 40 ∨ |ip y i j + 1 / 2| ≤ 1 / 40) ?_ ?_
      (fun _ => dich t01) (fun _ => dich t02) (fun _ => dich t03) (fun _ => dich t04) (fun _ => dich t05) (fun _ => dich t12) (fun _ => dich t13) (fun _ => dich t14) (fun _ => dich t15) (fun _ => dich t23) (fun _ => dich t24) (fun _ => dich t25) (fun _ => dich t34) (fun _ => dich t35) (fun _ => dich t45)
    · intro i j h hji
      rw [ip_comm]
      exact h (Ne.symm hji)
    · intro i h
      exact absurd rfl h
  obtain ⟨τ, hτ⟩ := nearB_of_graph hG hu hd hE
  have hu' : ∀ i, ‖(y ∘ τ) i‖ = 1 := fun i => hu (τ i)
  have hloc := local_B hu' hτ
  rw [energy_comp_perm] at hloc
  have hd0 : 0 ≤ devB (ip (y ∘ τ)) := by
    unfold devB
    linarith [sB_nonneg (ip (y ∘ τ)), cB_nonneg (ip (y ∘ τ))]
  obtain ⟨U, hU⟩ := congruent_B_of_dev hu' (by linarith)
  exact ⟨by linarith, τ, U, hU⟩

/-- **The theorem for one configuration**, from the statements of the certificates. -/
theorem main_of_cells {table : ℕ} (hG : Graph.graphOk table = true) (hI : CellI)
    (hII0 : CellII (-99 / 100) (-24 / 25)) (hII1 : CellII (-24 / 25) (-9 / 10))
    (hII2 : CellII (-9 / 10) (-4 / 5)) (hII3 : CellII (-4 / 5) (-7 / 10)) (hIII : CellIII)
    {x : Fin 6 → E4} (hx : IsConfiguration x) :
    13 / 2 ≤ energy x ∧ (energy x = 13 / 2 ↔ Congruent x confA ∨ Congruent x confB) := by
  obtain ⟨hu, hinj⟩ := hx
  have key : energy x ≤ 13 / 2 → energy x = 13 / 2 ∧ (Congruent x confA ∨ Congruent x confB) := by
    intro hE
    have hsep : ∀ i j : Fin 6, i ≠ j → ip x i j < 17 / 50 := fun i j hij => separation hu hinj hE hij
    obtain ⟨p, q, hpq, hmin⟩ := exists_min_pair x
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_pair hpq
    have huy : ∀ i, ‖(x ∘ σ) i‖ = 1 := fun i => hu (σ i)
    have hEy : energy (x ∘ σ) ≤ 13 / 2 := by
      rw [energy_comp_perm]
      exact hE
    have hne : ∀ i j : Fin 6, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
    have hT : ∀ i j : Fin 6, i ≠ j → ip (x ∘ σ) i j ≤ 17 / 50 := fun i j hij =>
      (hsep _ _ (hne i j hij)).le
    have hm : ∀ i j : Fin 6, i ≠ j → ip (x ∘ σ) 0 1 ≤ ip (x ∘ σ) i j := fun i j hij => by
      show ip x (σ 0) (σ 1) ≤ ip x (σ i) (σ j)
      rw [hσ0, hσ1]
      exact hmin _ _ (hne i j hij)
    by_cases c3 : ip (x ∘ σ) 0 1 ≤ -99 / 100
    · obtain ⟨he, U, hU⟩ := caseIII hIII huy hEy c3 hT
      rw [energy_comp_perm] at he
      exact ⟨he, Or.inl (congruent_of_perm σ U hU)⟩
    have c3' : -99 / 100 ≤ ip (x ∘ σ) 0 1 := (not_le.mp c3).le
    by_cases c0 : ip (x ∘ σ) 0 1 ≤ -24 / 25
    · exact absurd (hII0 _ huy c3' c0 fun i j hij => ⟨le_trans c3' (hm i j hij), hT i j hij⟩)
        (not_lt.mpr hEy)
    have c0' : -24 / 25 ≤ ip (x ∘ σ) 0 1 := (not_le.mp c0).le
    by_cases c1 : ip (x ∘ σ) 0 1 ≤ -9 / 10
    · exact absurd (hII1 _ huy c0' c1 fun i j hij => ⟨le_trans c0' (hm i j hij), hT i j hij⟩)
        (not_lt.mpr hEy)
    have c1' : -9 / 10 ≤ ip (x ∘ σ) 0 1 := (not_le.mp c1).le
    by_cases c2 : ip (x ∘ σ) 0 1 ≤ -4 / 5
    · exact absurd (hII2 _ huy c1' c2 fun i j hij => ⟨le_trans c1' (hm i j hij), hT i j hij⟩)
        (not_lt.mpr hEy)
    have c2' : -4 / 5 ≤ ip (x ∘ σ) 0 1 := (not_le.mp c2).le
    by_cases c4 : ip (x ∘ σ) 0 1 ≤ -7 / 10
    · exact absurd (hII3 _ huy c2' c4 fun i j hij => ⟨le_trans c2' (hm i j hij), hT i j hij⟩)
        (not_lt.mpr hEy)
    have c4' : -7 / 10 ≤ ip (x ∘ σ) 0 1 := (not_le.mp c4).le
    obtain ⟨he, τ, U, hU⟩ := caseI hG hI huy hEy (fun i j hij => le_trans c4' (hm i j hij)) hT
    rw [energy_comp_perm] at he
    exact ⟨he, Or.inr (congruent_of_perm (σ * τ) U hU)⟩
  refine ⟨?_, fun he => (key he.le).2, ?_⟩
  · by_contra hlt
    have h := (key (not_le.mp hlt).le).1
    linarith [not_le.mp hlt]
  · rintro (h | h)
    · rw [energy_of_congruent h, energy_confA]
    · rw [energy_of_congruent h, energy_confB]

/-- **The theorem for six points on the three-sphere**, from the statements of the certificates. -/
theorem harmonic6_of_cells {table : ℕ} (hG : Graph.graphOk table = true) (hI : CellI)
    (hII0 : CellII (-99 / 100) (-24 / 25)) (hII1 : CellII (-24 / 25) (-9 / 10))
    (hII2 : CellII (-9 / 10) (-4 / 5)) (hII3 : CellII (-4 / 5) (-7 / 10)) (hIII : CellIII) : Harmonic6 :=
  ⟨isConfiguration_confA, isConfiguration_confB, not_congruent_AB, energy_confA, energy_confB,
    fun _ hx => main_of_cells hG hI hII0 hII1 hII2 hII3 hIII hx⟩

/-- info: 'S3N6.harmonic6_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harmonic6_of_cells

end S3N6
