module

public import S3N6.LocalA
public import S3N6.LocalB

/-!
# The configurations A and B

The inner products of the configuration `confA` are `gramA`: `-1` for the antipodal pair, `-1 / 3` for two
vertices of the tetrahedron, and `0` otherwise. The inner products of `confB` are `gramB`: `-1 / 2` for two
vertices of the same triangle and `0` otherwise (`ip_confA`, `ip_confB`; the only computations with the
coordinates). Everything else follows from the inner products:

* `isConfiguration_confA`, `isConfiguration_confB`: six distinct points of the unit sphere;
* `energy_confA`, `energy_confB`: the energy is `13 / 2`;
* `congruent_of_gramA`, `congruent_of_gramB`: six points with the inner products of A, or of B, arise from
  the configuration by a linear isometry (four of the points span `ℝ⁴`, `exists_isometry_of_gram`);
* `congruent_A_of_dev`, `congruent_B_of_dev`: the same for points whose deviations vanish, the case of
  equality of the local theorems;
* `not_congruent_AB`: the two configurations are not congruent, since only A contains an antipodal pair;
* `energy_of_congruent`: congruent configurations have the same energy.
-/

@[expose] public section

namespace S3N6

open Finset

/-- The inner products of the configuration A. -/
noncomputable def gramA (i j : Fin 6) : ℝ :=
  if i = j then 1 else if i.val < 2 ∧ j.val < 2 then -1 else if 2 ≤ i.val ∧ 2 ≤ j.val then -1 / 3 else 0

/-- The inner products of the configuration B. -/
noncomputable def gramB (i j : Fin 6) : ℝ :=
  if i = j then 1 else if (i.val < 3 ↔ j.val < 3) then -1 / 2 else 0

theorem gramA_comm (i j : Fin 6) : gramA i j = gramA j i := by
  fin_cases i <;> fin_cases j <;> simp [gramA]

theorem gramB_comm (i j : Fin 6) : gramB i j = gramB j i := by
  fin_cases i <;> fin_cases j <;> simp [gramB]

theorem gramA_self (i : Fin 6) : gramA i i = 1 := by simp [gramA]

theorem gramB_self (i : Fin 6) : gramB i i = 1 := by simp [gramB]

theorem gramA_ne_one {i j : Fin 6} (hij : i ≠ j) : gramA i j ≠ 1 := by
  unfold gramA
  rw [if_neg hij]
  split_ifs <;> norm_num

theorem gramB_ne_one {i j : Fin 6} (hij : i ≠ j) : gramB i j ≠ 1 := by
  unfold gramB
  rw [if_neg hij]
  split_ifs <;> norm_num

/-- The values of `gramA` for the pairs `i < j`. -/
theorem gramA_vals : gramA 0 1 = -1 ∧ gramA 0 2 = 0 ∧ gramA 0 3 = 0 ∧ gramA 0 4 = 0 ∧ gramA 0 5 = 0 ∧ gramA 1 2 = 0 ∧ gramA 1 3 = 0 ∧ gramA 1 4 = 0 ∧ gramA 1 5 = 0 ∧ gramA 2 3 = -1 / 3 ∧ gramA 2 4 = -1 / 3 ∧ gramA 2 5 = -1 / 3 ∧ gramA 3 4 = -1 / 3 ∧ gramA 3 5 = -1 / 3 ∧ gramA 4 5 = -1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [gramA]

/-- The values of `gramB` for the pairs `i < j`. -/
theorem gramB_vals : gramB 0 1 = -1 / 2 ∧ gramB 0 2 = -1 / 2 ∧ gramB 0 3 = 0 ∧ gramB 0 4 = 0 ∧ gramB 0 5 = 0 ∧ gramB 1 2 = -1 / 2 ∧ gramB 1 3 = 0 ∧ gramB 1 4 = 0 ∧ gramB 1 5 = 0 ∧ gramB 2 3 = 0 ∧ gramB 2 4 = 0 ∧ gramB 2 5 = 0 ∧ gramB 3 4 = -1 / 2 ∧ gramB 3 5 = -1 / 2 ∧ gramB 4 5 = -1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [gramB]

/-! ## The inner products of the two configurations -/

/-- The inner product of `ℝ⁴` in coordinates. -/
theorem inner_eq_sum (v w : E4) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [mul_comm]

theorem ip_confA (i j : Fin 6) : ip confA i j = gramA i j := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    (unfold ip; rw [inner_eq_sum]; simp +decide [confA, gramA]) <;>
    (field_simp; nlinarith [h3])

theorem ip_confB (i j : Fin 6) : ip confB i j = gramB i j := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    (unfold ip; rw [inner_eq_sum]; simp +decide [confB, gramB]) <;>
    nlinarith [h3]

/-! ## Consequences of the inner products -/

theorem unit_of_gram {x : Fin 6 → E4} {G : Fin 6 → Fin 6 → ℝ} (h : ∀ i j, ip x i j = G i j)
    (hd : ∀ i, G i i = 1) (i : Fin 6) : ‖x i‖ = 1 :=
  norm_eq_one_of_inner (by
    have h1 := h i i
    rw [hd] at h1
    exact h1)

theorem injective_of_gram {x : Fin 6 → E4} {G : Fin 6 → Fin 6 → ℝ} (h : ∀ i j, ip x i j = G i j)
    (hd : ∀ i, G i i = 1) (hne : ∀ i j, i ≠ j → G i j ≠ 1) : Function.Injective x := by
  intro i j hij
  by_contra hcon
  apply hne i j hcon
  rw [← h i j]
  have h1 := h j j
  rw [hd] at h1
  unfold ip at h1 ⊢
  rw [hij]
  exact h1

theorem confA_unit (i : Fin 6) : ‖confA i‖ = 1 := unit_of_gram ip_confA gramA_self i

theorem confB_unit (i : Fin 6) : ‖confB i‖ = 1 := unit_of_gram ip_confB gramB_self i

/-- The configuration A consists of six distinct points of the unit sphere. -/
theorem isConfiguration_confA : IsConfiguration confA :=
  ⟨confA_unit, injective_of_gram ip_confA gramA_self fun _ _ h => gramA_ne_one h⟩

/-- The configuration B consists of six distinct points of the unit sphere. -/
theorem isConfiguration_confB : IsConfiguration confB :=
  ⟨confB_unit, injective_of_gram ip_confB gramB_self fun _ _ h => gramB_ne_one h⟩

/-- The energy of the configuration A. -/
theorem energy_confA : energy confA = 13 / 2 := by
  obtain ⟨g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45⟩ := gramA_vals
  rw [energy_eq' confA_unit]
  simp only [ip_confA]
  rw [g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45]
  norm_num [pot]

/-- The energy of the configuration B. -/
theorem energy_confB : energy confB = 13 / 2 := by
  obtain ⟨g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45⟩ := gramB_vals
  rw [energy_eq' confB_unit]
  simp only [ip_confB]
  rw [g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45]
  norm_num [pot]

/-- Six points with the inner products of the configuration A span `ℝ⁴`. -/
theorem span_of_gramA {b : Fin 6 → E4} (hb : ∀ i j, ip b i j = gramA i j) (v : E4) :
    ∃ c : Fin 6 → ℝ, ∑ i, c i • b i = v := by
  have hu : ∀ i, ‖b i‖ = 1 := unit_of_gram hb gramA_self
  have hinj : ∀ c0 c1 c2 c3 : ℝ, c0 • b 0 + c1 • b 2 + c2 • b 3 + c3 • b 4 = 0
      → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h0
    have hq := norm_sq_eq_Q6 hu c0 0 c1 c2 c3 0
    have e : c0 • b 0 + (0 : ℝ) • b 1 + c1 • b 2 + c2 • b 3 + c3 • b 4 + (0 : ℝ) • b 5
        = c0 • b 0 + c1 • b 2 + c2 • b 3 + c3 • b 4 := by module
    rw [e, h0, norm_zero] at hq
    unfold Q6 at hq
    obtain ⟨g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45⟩ := gramA_vals
    simp only [hb] at hq
    rw [g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45] at hq
    have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
      pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
    have q0 := sq_nonneg c0
    have q1 := sq_nonneg c1
    have q2 := sq_nonneg c2
    have q3 := sq_nonneg c3
    have q4 := sq_nonneg (c1 - c2)
    have q5 := sq_nonneg (c1 - c3)
    have q6 := sq_nonneg (c2 - c3)
    exact ⟨z c0 (by linarith only [hq, q0, q1, q2, q3, q4, q5, q6]),
      z c1 (by linarith only [hq, q0, q1, q2, q3, q4, q5, q6]),
      z c2 (by linarith only [hq, q0, q1, q2, q3, q4, q5, q6]),
      z c3 (by linarith only [hq, q0, q1, q2, q3, q4, q5, q6])⟩
  obtain ⟨c0, c1, c2, c3, hc⟩ := exists_comb4 _ _ _ _ hinj v
  refine ⟨![c0, 0, c1, c2, c3, 0], ?_⟩
  rw [Fin.sum_univ_six]
  simpa using hc

/-- Six points with the inner products of the configuration B span `ℝ⁴`. -/
theorem span_of_gramB {b : Fin 6 → E4} (hb : ∀ i j, ip b i j = gramB i j) (v : E4) :
    ∃ c : Fin 6 → ℝ, ∑ i, c i • b i = v := by
  have hu : ∀ i, ‖b i‖ = 1 := unit_of_gram hb gramB_self
  have hinj : ∀ c0 c1 c2 c3 : ℝ, c0 • b 0 + c1 • b 1 + c2 • b 3 + c3 • b 4 = 0
      → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h0
    have hq := norm_sq_eq_Q6 hu c0 c1 0 c2 c3 0
    have e : c0 • b 0 + c1 • b 1 + (0 : ℝ) • b 2 + c2 • b 3 + c3 • b 4 + (0 : ℝ) • b 5
        = c0 • b 0 + c1 • b 1 + c2 • b 3 + c3 • b 4 := by module
    rw [e, h0, norm_zero] at hq
    unfold Q6 at hq
    obtain ⟨g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45⟩ := gramB_vals
    simp only [hb] at hq
    rw [g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45] at hq
    have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
      pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
    have q0 := sq_nonneg c0
    have q1 := sq_nonneg c1
    have q2 := sq_nonneg c2
    have q3 := sq_nonneg c3
    have q4 := sq_nonneg (c0 - c1)
    have q5 := sq_nonneg (c2 - c3)
    exact ⟨z c0 (by linarith only [hq, q0, q1, q2, q3, q4, q5]),
      z c1 (by linarith only [hq, q0, q1, q2, q3, q4, q5]),
      z c2 (by linarith only [hq, q0, q1, q2, q3, q4, q5]),
      z c3 (by linarith only [hq, q0, q1, q2, q3, q4, q5])⟩
  obtain ⟨c0, c1, c2, c3, hc⟩ := exists_comb4 _ _ _ _ hinj v
  refine ⟨![c0, c1, 0, c2, c3, 0], ?_⟩
  rw [Fin.sum_univ_six]
  simpa using hc

/-- **Six points with the inner products of the configuration A are a copy of A.** -/
theorem congruent_of_gramA {y : Fin 6 → E4} (hG : ∀ i j, ip y i j = gramA i j) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i, U (confA i) = y i :=
  exists_isometry_of_gram confA y (fun i j => (hG i j).trans (ip_confA i j).symm) (span_of_gramA ip_confA)

/-- **Six points with the inner products of the configuration B are a copy of B.** -/
theorem congruent_of_gramB {y : Fin 6 → E4} (hG : ∀ i j, ip y i j = gramB i j) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i, U (confB i) = y i :=
  exists_isometry_of_gram confB y (fun i j => (hG i j).trans (ip_confB i j).symm) (span_of_gramB ip_confB)

/-- The case of equality of the local theorem at A. -/
theorem congruent_A_of_dev {y : Fin 6 → E4} (hu : ∀ i, ‖y i‖ = 1) (h : devA (ip y) ≤ 0) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i, U (confA i) = y i := by
  obtain ⟨v01, v02, v03, v04, v05, v12, v13, v14, v15, v23, v24, v25, v34, v35, v45⟩ := eq_of_devA h
  obtain ⟨g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45⟩ := gramA_vals
  refine congruent_of_gramA (forall_pairs (P := fun i j => ip y i j = gramA i j) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro i j hij
    rw [ip_comm, hij, gramA_comm]
  · intro i
    rw [ip_self hu, gramA_self]
  · rw [v01, g01]
  · rw [v02, g02]
  · rw [v03, g03]
  · rw [v04, g04]
  · rw [v05, g05]
  · rw [v12, g12]
  · rw [v13, g13]
  · rw [v14, g14]
  · rw [v15, g15]
  · rw [v23, g23]
  · rw [v24, g24]
  · rw [v25, g25]
  · rw [v34, g34]
  · rw [v35, g35]
  · rw [v45, g45]

/-- The case of equality of the local theorem at B. -/
theorem congruent_B_of_dev {y : Fin 6 → E4} (hu : ∀ i, ‖y i‖ = 1) (h : devB (ip y) ≤ 0) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i, U (confB i) = y i := by
  obtain ⟨v01, v02, v03, v04, v05, v12, v13, v14, v15, v23, v24, v25, v34, v35, v45⟩ := eq_of_devB h
  obtain ⟨g01, g02, g03, g04, g05, g12, g13, g14, g15, g23, g24, g25, g34, g35, g45⟩ := gramB_vals
  refine congruent_of_gramB (forall_pairs (P := fun i j => ip y i j = gramB i j) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro i j hij
    rw [ip_comm, hij, gramB_comm]
  · intro i
    rw [ip_self hu, gramB_self]
  · rw [v01, g01]
  · rw [v02, g02]
  · rw [v03, g03]
  · rw [v04, g04]
  · rw [v05, g05]
  · rw [v12, g12]
  · rw [v13, g13]
  · rw [v14, g14]
  · rw [v15, g15]
  · rw [v23, g23]
  · rw [v24, g24]
  · rw [v25, g25]
  · rw [v34, g34]
  · rw [v35, g35]
  · rw [v45, g45]

/-! ## Congruence -/

/-- Congruent configurations have the same energy. -/
theorem energy_of_congruent {y x : Fin 6 → E4} (h : Congruent y x) : energy y = energy x := by
  obtain ⟨U, σ, hy⟩ := h
  have e : y = fun i => U ((x ∘ σ) i) := funext hy
  rw [e, energy_isometry, energy_comp_perm]

/-- **The configurations A and B are not congruent**: A contains an antipodal pair, B does not. -/
theorem not_congruent_AB : ¬ Congruent confA confB := by
  rintro ⟨U, σ, h⟩
  have h1 : ip confA 0 1 = ip confB (σ 0) (σ 1) := by
    unfold ip
    rw [h 0, h 1, LinearIsometryEquiv.inner_map_map]
  rw [ip_confA, ip_confB] at h1
  have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have e1 : gramA 0 1 = -1 := gramA_vals.1
  have e2 : gramB (σ 0) (σ 1) = -1 / 2 ∨ gramB (σ 0) (σ 1) = 0 := by
    unfold gramB
    rw [if_neg hne]
    by_cases hc : ((σ 0).val < 3 ↔ (σ 1).val < 3)
    · exact Or.inl (if_pos hc)
    · exact Or.inr (if_neg hc)
  rcases e2 with e2 | e2
  · rw [e1, e2] at h1
    norm_num at h1
  · rw [e1, e2] at h1
    norm_num at h1

/-- info: 'S3N6.congruent_A_of_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms congruent_A_of_dev

end S3N6
