module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-!
# The harmonic energy of six points on the three-sphere: the statement

This file contains the statement of the theorem and nothing else. It uses the real numbers, the Euclidean
space `ℝ⁴`, its linear isometries and the square root of Mathlib, and no file of the library `CAP`.

**The configurations.** The configuration `confA` consists of the antipodal pair `(0, 0, 0, ±1)` and of the
four vertices `(1, 1, 1, 0) / √3`, `(1, -1, -1, 0) / √3`, `(-1, 1, -1, 0) / √3`, `(-1, -1, 1, 0) / √3` of a
regular tetrahedron on the orthogonal great two-sphere. The configuration `confB` consists of two
equilateral triangles on orthogonal great circles: the points `(1, 0, 0, 0)`, `(-1 / 2, ±√3 / 2, 0, 0)` and
`(0, 0, 1, 0)`, `(0, 0, -1 / 2, ±√3 / 2)`.

**The theorem** (`Harmonic6`). `confA` and `confB` consist of six distinct points of the unit sphere of
`ℝ⁴`, they are not congruent, and `energy confA = energy confB = 13 / 2`. Every configuration `x` of six
distinct points of the unit sphere satisfies `13 / 2 ≤ energy x`, and equality holds if and only if `x`
arises from `confA` or from `confB` by a linear isometry and a relabelling of the points. Here
`energy x = ∑_{i < j} 1 / |x i - x j|²` is the harmonic energy.

The hypothesis that the points of `x` are distinct is needed in this form: for two equal points Lean
evaluates `1 / 0` to `0`, whereas the energy of such a configuration is infinite.

The file states the theorem as a proposition. Its proof is `N6A.harmonic6` in
`Certificates/Theorem/N6A.lean`, and `Showcase_WithProofs.lean` restates the theorem with its own
definitions.
-/

@[expose] public section

namespace S3N6

open Finset

/-- Four-dimensional Euclidean space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The harmonic energy of six points of `ℝ⁴`: the sum of `1 / |x i - x j|²` over the pairs `i < j`. -/
noncomputable def energy (x : Fin 6 → E4) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2

/-- Six distinct points of the unit sphere of `ℝ⁴`. -/
def IsConfiguration (x : Fin 6 → E4) : Prop := (∀ i, ‖x i‖ = 1) ∧ Function.Injective x

/-- The configuration `y` arises from `x` by a linear isometry of `ℝ⁴` and a relabelling of the points. -/
def Congruent (y x : Fin 6 → E4) : Prop :=
  ∃ (U : E4 ≃ₗᵢ[ℝ] E4) (σ : Equiv.Perm (Fin 6)), ∀ i, y i = U (x (σ i))

/-- **The antipodal pair with the orthogonal regular tetrahedron.** The points `0, 1` are the pair, the
points `2, …, 5` are the vertices of the tetrahedron. -/
noncomputable def confA : Fin 6 → E4 :=
  ![!₂[0, 0, 0, 1], !₂[0, 0, 0, -1], !₂[1 / √3, 1 / √3, 1 / √3, 0], !₂[1 / √3, -1 / √3, -1 / √3, 0],
    !₂[-1 / √3, 1 / √3, -1 / √3, 0], !₂[-1 / √3, -1 / √3, 1 / √3, 0]]

/-- **Two equilateral triangles on orthogonal great circles.** The points `0, 1, 2` are the vertices of
the first triangle, the points `3, 4, 5` those of the second. -/
noncomputable def confB : Fin 6 → E4 :=
  ![!₂[1, 0, 0, 0], !₂[-1 / 2, √3 / 2, 0, 0], !₂[-1 / 2, -√3 / 2, 0, 0], !₂[0, 0, 1, 0],
    !₂[0, 0, -1 / 2, √3 / 2], !₂[0, 0, -1 / 2, -√3 / 2]]

/-- **The theorem for six points on the three-sphere**, as a proposition: the minimum of the harmonic
energy of six points on the unit sphere of `ℝ⁴` is `13 / 2`, and the minimizers are, up to linear
isometries and relabelling, exactly the two configurations `confA` and `confB`. -/
def Harmonic6 : Prop :=
  IsConfiguration confA ∧ IsConfiguration confB ∧ ¬ Congruent confA confB
    ∧ energy confA = 13 / 2 ∧ energy confB = 13 / 2
    ∧ ∀ x : Fin 6 → E4, IsConfiguration x →
        13 / 2 ≤ energy x ∧ (energy x = 13 / 2 ↔ Congruent x confA ∨ Congruent x confB)

end S3N6
