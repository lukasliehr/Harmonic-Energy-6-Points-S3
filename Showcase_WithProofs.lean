import Mathlib
import Certificates.Theorem.N6A

/-!
# The minimal harmonic energy of 6 points on the sphere S³

The harmonic energy of a configuration of points on the unit sphere `S³` of `ℝ⁴` is the sum of
`1 / r²` over all pairs of points, where `r` is the distance of the two points of a pair. It is
the electrostatic energy of unit charges at these points: in `ℝ⁴` the potential of a point charge
is proportional to `1 / r²`.

This file states which configurations of 6 points on `S³` have the least harmonic energy. There
are two of them: an antipodal pair together with a regular tetrahedron on the orthogonal great
two-sphere, and two equilateral triangles on orthogonal great circles. Both have the energy
`13 / 2`, they are not congruent, and every minimizer arises from one of the two by an orthogonal
transformation and a relabelling of the points.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section
open Real

namespace Harmonic6S3

/-! ## Configurations and harmonic energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Six distinct points on the unit sphere `S³` of `ℝ⁴`. -/
def IsConfiguration (Y : Fin 6 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The harmonic energy, summed over the 15 unordered pairs of points: a pair at the distance
`r` contributes `1 / r²`. Here `‖·‖` is the Euclidean norm, and `∑ j with i < j` is the sum over
all `j` with `i < j`.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 6 → Point) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6 with i < j, 1 / ‖Y i - Y j‖ ^ 2

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that is, of
the orthogonal transformations (rotations and reflections), and `Equiv.Perm (Fin 6)` is the type
of the permutations of the labels `0, …, 5`. -/
def Congruent (Y Z : Fin 6 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 6)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z₁` and `Z₂` are configurations of the same energy that attain the minimum of the energy
among all configurations, and a configuration has this energy exactly when it is a congruent copy
of `Z₁` or of `Z₂`. -/
def AreTheMinimizers (Z₁ Z₂ : Fin 6 → Point) : Prop :=
  IsConfiguration Z₁ ∧ IsConfiguration Z₂ ∧ E Z₁ = E Z₂ ∧
    ∀ Y, IsConfiguration Y →
      E Z₁ ≤ E Y ∧ (E Y = E Z₁ ↔ Congruent Y Z₁ ∨ Congruent Y Z₂)

/-! ## The two minimizers -/

/-- `A` consists of the antipodal pair `(0, 0, 0, ±1)` and of the four vertices
`(1, 1, 1, 0) / √3`, `(1, -1, -1, 0) / √3`, `(-1, 1, -1, 0) / √3`, `(-1, -1, 1, 0) / √3` of a
regular tetrahedron on the unit sphere of the orthogonal hyperplane.
Here `!₂[x₁, x₂, x₃, x₄]` is the Euclidean vector with the coordinates `(x₁, x₂, x₃, x₄)`, and
`![x₀, …, x₅]` is the family with the entries `x₀, …, x₅`. -/
def A : Fin 6 → Point :=
  ![!₂[0, 0, 0, 1], !₂[0, 0, 0, -1],
    !₂[1 / √3, 1 / √3, 1 / √3, 0], !₂[1 / √3, -1 / √3, -1 / √3, 0],
    !₂[-1 / √3, 1 / √3, -1 / √3, 0], !₂[-1 / √3, -1 / √3, 1 / √3, 0]]

/-- `B` consists of the vertices `(1, 0, 0, 0)`, `(-1 / 2, ±√3 / 2, 0, 0)` of an equilateral
triangle on the unit circle of the plane of the first two coordinates, and of the vertices
`(0, 0, 1, 0)`, `(0, 0, -1 / 2, ±√3 / 2)` of an equilateral triangle on the unit circle of the
orthogonal plane. -/
def B : Fin 6 → Point :=
  ![!₂[1, 0, 0, 0], !₂[-1 / 2, √3 / 2, 0, 0], !₂[-1 / 2, -√3 / 2, 0, 0],
    !₂[0, 0, 1, 0], !₂[0, 0, -1 / 2, √3 / 2], !₂[0, 0, -1 / 2, -√3 / 2]]

/-! ## The main theorem -/

/-- **The minimal harmonic energy of 6 points on `S³`.** Here `E` is the harmonic energy, the sum
of `1 / ‖Y i - Y j‖²` over the pairs of points, `A` is the antipodal pair with the orthogonal
regular tetrahedron, and `B` consists of two equilateral triangles on orthogonal great circles.

* `A` and `B` are configurations of 6 distinct points on the unit sphere of `ℝ⁴` with
  `E(A) = E(B)`, every such configuration `Y` satisfies `E(A) ≤ E(Y)`, and equality holds exactly
  when `Y` arises from `A` or from `B` by an orthogonal transformation and a relabelling of the
  points.
* `A` and `B` do not arise from each other in this way: there are exactly two minimizers.
* The minimal energy is `E(A) = E(B) = 13 / 2`. -/
theorem harmonic_energy_6_points_S3 :
    AreTheMinimizers A B ∧ ¬ Congruent A B ∧ E A = 13 / 2 := by
  -- The theorem of the proof (`Certificates/Theorem/N6A.lean`): the definitions `S3N6.energy`,
  -- `S3N6.IsConfiguration`, `S3N6.Congruent`, `S3N6.confA` and `S3N6.confB` of
  -- `LeanCode/S3N6/Statement.lean` are those of this file under other names.
  obtain ⟨hA, hB, hAB, eA, eB, hmin⟩ : S3N6.Harmonic6 := N6A.harmonic6
  have eA' : E A = 13 / 2 := eA
  have eB' : E B = 13 / 2 := eB
  refine ⟨⟨hA, hB, eA'.trans eB'.symm, fun Y hY => ?_⟩, hAB, eA'⟩
  obtain ⟨hle, heq⟩ := hmin Y hY
  rw [eA']
  exact ⟨hle, heq⟩

/-- info: 'Harmonic6S3.harmonic_energy_6_points_S3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harmonic_energy_6_points_S3

end Harmonic6S3
