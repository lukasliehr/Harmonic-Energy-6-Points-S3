module

public import S3N6.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Linear algebra in `ℝ⁴`

Three statements on families of vectors of `E4 = EuclideanSpace ℝ (Fin 4)` that use the dimension of the space.

* `exists_comb4`: four vectors without a nontrivial linear relation span `ℝ⁴`.
* `exists_dep6`: six vectors satisfy a nontrivial linear relation in which a prescribed coefficient vanishes
  (five vectors of `ℝ⁴` are linearly dependent).
* `exists_isometry_of_gram`: if the family `b` spans `ℝ⁴` and the family `y` has the same inner products,
  then a linear isometry maps `b i` to `y i` for all `i`.
-/

@[expose] public section

namespace S3N6

open Finset

/-- Four vectors of `ℝ⁴` without a nontrivial linear relation span `ℝ⁴`. -/
theorem exists_comb4 (v0 v1 v2 v3 : E4)
    (hinj : ∀ c0 c1 c2 c3 : ℝ, c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3 = 0 → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0)
    (w : E4) : ∃ c0 c1 c2 c3 : ℝ, c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3 = w := by
  let T : (Fin 4 → ℝ) →ₗ[ℝ] E4 := Fintype.linearCombination ℝ ![v0, v1, v2, v3]
  have hT : ∀ c : Fin 4 → ℝ, T c = c 0 • v0 + c 1 • v1 + c 2 • v2 + c 3 • v3 := by
    intro c
    simp [T, Fintype.linearCombination_apply, Fin.sum_univ_four]
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun c hc => ?_
    rw [hT] at hc
    obtain ⟨h0, h1, h2, h3⟩ := hinj _ _ _ _ hc
    funext k
    fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi
  obtain ⟨c, hc⟩ := hsurj w
  exact ⟨c 0, c 1, c 2, c 3, by rw [← hT]; exact hc⟩

/-- Six vectors of `ℝ⁴` satisfy a nontrivial linear relation in which a prescribed coefficient vanishes. -/
theorem exists_dep6 (x : Fin 6 → E4) (w : Fin 6) :
    ∃ c : Fin 6 → ℝ, c ≠ 0 ∧ c w = 0 ∧ ∑ k, c k • x k = 0 := by
  let T : (Fin 6 → ℝ) →ₗ[ℝ] E4 × ℝ := (Fintype.linearCombination ℝ x).prod (LinearMap.proj w)
  have hni : ¬ Function.Injective T := fun hi => by
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp at h
  rw [injective_iff_map_eq_zero] at hni
  obtain ⟨c, hc'⟩ := not_forall.mp hni
  obtain ⟨hc, hne⟩ := Classical.not_imp.mp hc'
  have h1 : (Fintype.linearCombination ℝ x) c = 0 := congrArg Prod.fst hc
  have h2 : c w = 0 := congrArg Prod.snd hc
  rw [Fintype.linearCombination_apply] at h1
  exact ⟨c, hne, h2, h1⟩

/-- **Two families with the same Gram matrix.** If the family `b` spans `ℝ⁴` and the family `y` has the same
inner products, then a linear isometry maps `b` to `y`. -/
theorem exists_isometry_of_gram (b y : Fin 6 → E4)
    (hG : ∀ i j, inner ℝ (y i) (y j) = inner ℝ (b i) (b j))
    (hspan : ∀ v : E4, ∃ c : Fin 6 → ℝ, ∑ i, c i • b i = v) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ i, U (b i) = y i := by
  let Φb : (Fin 6 → ℝ) →ₗ[ℝ] E4 := Fintype.linearCombination ℝ b
  let Φy : (Fin 6 → ℝ) →ₗ[ℝ] E4 := Fintype.linearCombination ℝ y
  have hΦb : ∀ c, Φb c = ∑ i, c i • b i := fun c => Fintype.linearCombination_apply ℝ b c
  have hΦy : ∀ c, Φy c = ∑ i, c i • y i := fun c => Fintype.linearCombination_apply ℝ y c
  -- the two linear combinations with the same coefficients have the same norm
  have hn : ∀ c, ‖Φy c‖ = ‖Φb c‖ := by
    intro c
    have h2 : ‖Φy c‖ ^ 2 = ‖Φb c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hΦb, hΦy]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hG]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  have hsurj : Function.Surjective Φb := fun v => by
    obtain ⟨c, hc⟩ := hspan v
    exact ⟨c, by rw [hΦb]; exact hc⟩
  obtain ⟨s, hs⟩ := Φb.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hs' : ∀ v, Φb (s v) = v := fun v => by
    have h := LinearMap.congr_fun hs v
    simpa using h
  let L : E4 →ₗ[ℝ] E4 := Φy ∘ₗ s
  have hL : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    show ‖Φy (s v)‖ = ‖v‖
    rw [hn, hs']
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨L, hL⟩ rfl, fun i => ?_⟩
  have e1 : Φb (Pi.single i 1) = b i := by
    show Fintype.linearCombination ℝ b (Pi.single i 1) = b i
    rw [Fintype.linearCombination_apply_single, one_smul]
  have e2 : Φy (Pi.single i 1) = y i := by
    show Fintype.linearCombination ℝ y (Pi.single i 1) = y i
    rw [Fintype.linearCombination_apply_single, one_smul]
  have h1 : Φy (s (b i) - Pi.single i 1) = 0 := by
    rw [← norm_eq_zero, hn, map_sub, hs', e1, sub_self, norm_zero]
  rw [map_sub, sub_eq_zero, e2] at h1
  exact h1

/-- info: 'S3N6.exists_isometry_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isometry_of_gram

end S3N6
