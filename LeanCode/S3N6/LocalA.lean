module

public import S3N6.Linear

/-!
# The local theorem at the configuration A

The configuration A consists of an antipodal pair and of a regular tetrahedron on the orthogonal great
two-sphere: the inner products are `-1` for the pair, `-1 / 3` for two points of the tetrahedron, and `0`
otherwise. Here the pair has the labels `0, 1` and the tetrahedron the labels `2, 3, 4, 5`.

`local_A`: let `x` be six points of the unit sphere of `ℝ⁴` such that the sum `devA` of the squares of the
fifteen deviations of the inner products from those of A is at most `9 / 5000` (`NearA`, `nearA_of`). Then

  `energy x ≥ 13 / 2 + (1 / 50) * devA`.

So `energy x ≥ 13 / 2`, and equality holds only if all inner products are those of A (`eq_of_devA`).

The proof (Section 3.5 of `AnalyticArguments`) has the same steps as that of `local_B`:

* `pot t ≥ pot a + pot' a (t - a) + κ (t - a) ^ 2` near `a = -1`, `a = 0` and `a = -1 / 3`, with
  `κ = 1 / 16`, `10 / 21` and `135 / 664` (`pot_ge_neg_one`, `pot_ge_zero'`, `pot_ge_third`).
* With `wP = x 0 + x 1` and `wR = x 2 + x 3 + x 4 + x 5` the linear terms add up to
  `(1 / 16) |wP|² + (1 / 2) ⟪wP, wR⟫ + (9 / 64) |wR|²`, an indefinite form, which equals
  `(3 / 20) |wP + (7 / 6) wR|² + (1 / 1344) |wR|² - (7 / 80) |w|²` with `w = wP - (6 / 7) wR` (`energy_A`).
* The vectors `x 0 - x 1`, `x 2 - x 5`, `x 3 - x 5`, `x 4 - x 5` span `ℝ⁴`: on the coefficient vectors
  `g = (a, -a, g2, g3, g4, g5)` with `g2 + g3 + g4 + g5 = 0` the quadratic form of the Gram matrix is at
  least `191 / 200` times that of the configuration A, which is `4 a² + (4 / 3) ∑ (g r)²` (`gramA_lower`; the
  perturbation is estimated by `frob_bound`). So `w = ∑ g i • x i` for such a `g`, and a weighted
  Cauchy–Schwarz inequality gives `|w|² ≤ (200 / 191) zA`, where `zA` is a quadratic form of the deviations
  (`wbound_A`).
* `zA ≤ (1899 / 392) ∑ cross Δ² + (486 / 245) ∑ tetrahedron Δ²` (`zA_le`).
-/

@[expose] public section

namespace S3N6

/-- The square of the deviation of the pair. -/
noncomputable def pA (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 1 + 1) ^ 2

/-- The sum of the squares of the deviations for a point of the pair and a point of the tetrahedron. -/
noncomputable def cA (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  T 0 2 ^ 2 + T 0 3 ^ 2 + T 0 4 ^ 2 + T 0 5 ^ 2 + T 1 2 ^ 2 + T 1 3 ^ 2 + T 1 4 ^ 2 + T 1 5 ^ 2

/-- The sum of the squares of the deviations for the pairs of points of the tetrahedron. -/
noncomputable def rA (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (T 2 3 + 1 / 3) ^ 2 + (T 2 4 + 1 / 3) ^ 2 + (T 2 5 + 1 / 3) ^ 2 + (T 3 4 + 1 / 3) ^ 2 + (T 3 5 + 1 / 3) ^ 2
    + (T 4 5 + 1 / 3) ^ 2

/-- The sum of the squares of the deviations of the inner products from those of the configuration A. -/
noncomputable def devA (T : Fin 6 → Fin 6 → ℝ) : ℝ := pA T + cA T + rA T

theorem pA_nonneg (T : Fin 6 → Fin 6 → ℝ) : 0 ≤ pA T := by
  unfold pA
  positivity

theorem cA_nonneg (T : Fin 6 → Fin 6 → ℝ) : 0 ≤ cA T := by
  unfold cA
  positivity

theorem rA_nonneg (T : Fin 6 → Fin 6 → ℝ) : 0 ≤ rA T := by
  unfold rA
  positivity

/-- The inner products `T i j`, `i < j`, are close to those of the configuration A with the pair `0, 1` and
the tetrahedron `2, 3, 4, 5`. -/
structure NearA (T : Fin 6 → Fin 6 → ℝ) : Prop where
  h01lo : 0 ≤ T 0 1 + 1
  h01 : |T 0 1 + 1| ≤ 1 / 20
  h02 : |T 0 2| ≤ 1 / 20
  h03 : |T 0 3| ≤ 1 / 20
  h04 : |T 0 4| ≤ 1 / 20
  h05 : |T 0 5| ≤ 1 / 20
  h12 : |T 1 2| ≤ 1 / 20
  h13 : |T 1 3| ≤ 1 / 20
  h14 : |T 1 4| ≤ 1 / 20
  h15 : |T 1 5| ≤ 1 / 20
  h23 : |T 2 3 + 1 / 3| ≤ 1 / 20
  h24 : |T 2 4 + 1 / 3| ≤ 1 / 20
  h25 : |T 2 5 + 1 / 3| ≤ 1 / 20
  h34 : |T 3 4 + 1 / 3| ≤ 1 / 20
  h35 : |T 3 5 + 1 / 3| ≤ 1 / 20
  h45 : |T 4 5 + 1 / 3| ≤ 1 / 20
  hS : devA T ≤ 9 / 5000

/-- The hypothesis of the local theorem follows from the bound for the sum of the squares. -/
theorem nearA_of {T : Fin 6 → Fin 6 → ℝ} (h0 : 0 ≤ T 0 1 + 1) (hS : devA T ≤ 9 / 5000) : NearA T := by
  have hS' := hS
  unfold devA pA cA rA at hS'
  have q01 := sq_nonneg (T 0 1 + 1)
  have q02 := sq_nonneg (T 0 2)
  have q03 := sq_nonneg (T 0 3)
  have q04 := sq_nonneg (T 0 4)
  have q05 := sq_nonneg (T 0 5)
  have q12 := sq_nonneg (T 1 2)
  have q13 := sq_nonneg (T 1 3)
  have q14 := sq_nonneg (T 1 4)
  have q15 := sq_nonneg (T 1 5)
  have q23 := sq_nonneg (T 2 3 + 1 / 3)
  have q24 := sq_nonneg (T 2 4 + 1 / 3)
  have q25 := sq_nonneg (T 2 5 + 1 / 3)
  have q34 := sq_nonneg (T 3 4 + 1 / 3)
  have q35 := sq_nonneg (T 3 5 + 1 / 3)
  have q45 := sq_nonneg (T 4 5 + 1 / 3)
  have z : ∀ y : ℝ, y ^ 2 ≤ 9 / 5000 → |y| ≤ 1 / 20 := fun y hy =>
    abs_le.mpr ⟨by nlinarith only [hy], by nlinarith only [hy]⟩
  exact ⟨h0, z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), z _ (by linarith only [hS', q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45]), hS⟩

/-- The potential near `-1`. -/
theorem pot_ge_neg_one {t : ℝ} (h0 : 0 ≤ t + 1) (h : |t + 1| ≤ 1 / 20) :
    1 / 4 + 1 / 8 * (t + 1) + 1 / 16 * (t + 1) ^ 2 ≤ pot t := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : (0 : ℝ) ≤ (t + 1) ^ 3 := pow_nonneg h0 3
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h3]

/-- The potential near `0`. -/
theorem pot_ge_zero' {t : ℝ} (h : |t| ≤ 1 / 20) : 1 / 2 + 1 / 2 * t + 10 / 21 * t ^ 2 ≤ pot t := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : (0 : ℝ) ≤ t ^ 2 * (1 + 20 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h3]

/-- The potential near `-1 / 3`. -/
theorem pot_ge_third {t : ℝ} (h : |t + 1 / 3| ≤ 1 / 20) :
    3 / 8 + 9 / 32 * (t + 1 / 3) + 135 / 664 * (t + 1 / 3) ^ 2 ≤ pot t := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : (0 : ℝ) ≤ (t + 1 / 3) ^ 2 * (27 / 1328 + 135 / 332 * (t + 1 / 3)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h3]

/-- **The quadratic form of the Gram matrix on the coefficient vectors `(a, -a, g2, g3, g4, g5)` with
`g2 + g3 + g4 + g5 = 0`.** -/
theorem gramA_lower {T : Fin 6 → Fin 6 → ℝ} (h : NearA T) (a g2 g3 g4 : ℝ) :
    191 / 200 * (4 * a ^ 2 + 4 / 3 * (g2 ^ 2 + g3 ^ 2 + g4 ^ 2 + (-g2 - g3 - g4) ^ 2))
      ≤ Q6 T a (-a) g2 g3 g4 (-g2 - g3 - g4) := by
  have hS := h.hS
  unfold devA pA cA rA at hS
  have f := frob_bound (g0 := a) (g1 := (-a)) (g2 := g2) (g3 := g3) (g4 := g4) (g5 := (-g2 - g3 - g4)) (d01 := (T 0 1 + 1)) (d02 := T 0 2) (d03 := T 0 3) (d04 := T 0 4) (d05 := T 0 5) (d12 := T 1 2) (d13 := T 1 3) (d14 := T 1 4) (d15 := T 1 5) (d23 := (T 2 3 + 1 / 3)) (d24 := (T 2 4 + 1 / 3)) (d25 := (T 2 5 + 1 / 3)) (d34 := (T 3 4 + 1 / 3)) (d35 := (T 3 5 + 1 / 3)) (d45 := (T 4 5 + 1 / 3)) (ν := 3 / 50)
    (by norm_num) (by linarith only [hS])
  have qa := sq_nonneg a
  unfold Q6
  linarith only [f, qa]

/-- The entry `0` of the vector `d`: the inner product of the point `0` with `w`, in terms of the deviations. -/
noncomputable def dA0 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 1 + 1) - 6 / 7 * (T 0 2 + T 0 3 + T 0 4 + T 0 5)

/-- The entry `1` of the vector `d`: the inner product of the point `1` with `w`, in terms of the deviations. -/
noncomputable def dA1 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 1 + 1) - 6 / 7 * (T 1 2 + T 1 3 + T 1 4 + T 1 5)

/-- The entry `2` of the vector `d`: the inner product of the point `2` with `w`, in terms of the deviations. -/
noncomputable def dA2 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 2 + T 1 2) - 6 / 7 * ((T 2 3 + 1 / 3) + (T 2 4 + 1 / 3) + (T 2 5 + 1 / 3))

/-- The entry `3` of the vector `d`: the inner product of the point `3` with `w`, in terms of the deviations. -/
noncomputable def dA3 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 3 + T 1 3) - 6 / 7 * ((T 2 3 + 1 / 3) + (T 3 4 + 1 / 3) + (T 3 5 + 1 / 3))

/-- The entry `4` of the vector `d`: the inner product of the point `4` with `w`, in terms of the deviations. -/
noncomputable def dA4 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 4 + T 1 4) - 6 / 7 * ((T 2 4 + 1 / 3) + (T 3 4 + 1 / 3) + (T 4 5 + 1 / 3))

/-- The entry `5` of the vector `d`: the inner product of the point `5` with `w`, in terms of the deviations. -/
noncomputable def dA5 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 5 + T 1 5) - 6 / 7 * ((T 2 5 + 1 / 3) + (T 3 5 + 1 / 3) + (T 4 5 + 1 / 3))

/-- The quadratic form of the deviations that bounds `|w|²`. -/
noncomputable def zA (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (dA0 T - dA1 T) ^ 2 / 4 + 3 / 4 * ((dA2 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4) ^ 2 + (dA3 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4) ^ 2 + (dA4 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4) ^ 2 + (dA5 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4) ^ 2)

/-- **The bound for `|w|²`.** If `W` is the value of the quadratic form of the Gram matrix at a coefficient
vector `g = (a, -a, g2, g3, g4, g5)` with `g2 + g3 + g4 + g5 = 0`, and also the value of the bilinear form at
`g` and `(1, 1, -6 / 7, -6 / 7, -6 / 7, -6 / 7)`, then `W ≤ (200 / 191) zA`. -/
theorem wbound_A {T : Fin 6 → Fin 6 → ℝ} (h : NearA T) {a g2 g3 g4 W : ℝ}
    (hQ : W = Q6 T a (-a) g2 g3 g4 (-g2 - g3 - g4))
    (hB : W = B6 T a (-a) g2 g3 g4 (-g2 - g3 - g4) 1 1 (-6 / 7) (-6 / 7) (-6 / 7) (-6 / 7)) :
    W ≤ 200 / 191 * zA T := by
  have h1 := gramA_lower h a g2 g3 g4
  rw [← hQ] at h1
  unfold B6 at hB
  have s0 := sq_nonneg (a - 200 / 191 * (dA0 T - dA1 T) / 4)
  have s1 := sq_nonneg (g2 - 200 / 191 * (3 / 4) * (dA2 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4))
  have s2 := sq_nonneg (g3 - 200 / 191 * (3 / 4) * (dA3 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4))
  have s3 := sq_nonneg (g4 - 200 / 191 * (3 / 4) * (dA4 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4))
  have s4 := sq_nonneg ((-g2 - g3 - g4) - 200 / 191 * (3 / 4) * (dA5 T - (dA2 T + dA3 T + dA4 T + dA5 T) / 4))
  unfold zA
  unfold dA0 dA1 dA2 dA3 dA4 dA5 at *
  linarith only [h1, hB, s0, s1, s2, s3, s4]

/-- `zA` in terms of the squares of the deviations. -/
theorem zA_le (T : Fin 6 → Fin 6 → ℝ) : zA T ≤ 1899 / 392 * cA T + 486 / 245 * rA T := by
  unfold zA dA0 dA1 dA2 dA3 dA4 dA5 cA rA
  linarith only [sq_nonneg ((T 0 2 - T 1 2) - (T 0 3 - T 1 3)),
    sq_nonneg ((T 0 2 - T 1 2) - (T 0 4 - T 1 4)),
    sq_nonneg ((T 0 2 - T 1 2) - (T 0 5 - T 1 5)),
    sq_nonneg ((T 0 3 - T 1 3) - (T 0 4 - T 1 4)),
    sq_nonneg ((T 0 3 - T 1 3) - (T 0 5 - T 1 5)),
    sq_nonneg ((T 0 4 - T 1 4) - (T 0 5 - T 1 5)),
    sq_nonneg (T 0 2 + T 1 2),
    sq_nonneg (T 0 3 + T 1 3),
    sq_nonneg (T 0 4 + T 1 4),
    sq_nonneg (T 0 5 + T 1 5),
    sq_nonneg ((T 0 2 + T 1 2) + (T 0 3 + T 1 3) + (T 0 4 + T 1 4) + (T 0 5 + T 1 5)),
    sq_nonneg (T 0 2 - T 1 2),
    sq_nonneg (T 0 3 - T 1 3),
    sq_nonneg (T 0 4 - T 1 4),
    sq_nonneg (T 0 5 - T 1 5),
    sq_nonneg (5 * ((T 0 2 + T 1 2) - ((T 0 2 + T 1 2) + (T 0 3 + T 1 3) + (T 0 4 + T 1 4) + (T 0 5 + T 1 5)) / 4) + 4 * (6 / 7 * (((T 2 3 + 1 / 3) + (T 2 4 + 1 / 3) + (T 2 5 + 1 / 3)) - (((T 2 3 + 1 / 3) + (T 2 4 + 1 / 3) + (T 2 5 + 1 / 3)) + ((T 2 3 + 1 / 3) + (T 3 4 + 1 / 3) + (T 3 5 + 1 / 3)) + ((T 2 4 + 1 / 3) + (T 3 4 + 1 / 3) + (T 4 5 + 1 / 3)) + ((T 2 5 + 1 / 3) + (T 3 5 + 1 / 3) + (T 4 5 + 1 / 3))) / 4))),
    sq_nonneg (5 * ((T 0 3 + T 1 3) - ((T 0 2 + T 1 2) + (T 0 3 + T 1 3) + (T 0 4 + T 1 4) + (T 0 5 + T 1 5)) / 4) + 4 * (6 / 7 * (((T 2 3 + 1 / 3) + (T 3 4 + 1 / 3) + (T 3 5 + 1 / 3)) - (((T 2 3 + 1 / 3) + (T 2 4 + 1 / 3) + (T 2 5 + 1 / 3)) + ((T 2 3 + 1 / 3) + (T 3 4 + 1 / 3) + (T 3 5 + 1 / 3)) + ((T 2 4 + 1 / 3) + (T 3 4 + 1 / 3) + (T 4 5 + 1 / 3)) + ((T 2 5 + 1 / 3) + (T 3 5 + 1 / 3) + (T 4 5 + 1 / 3))) / 4))),
    sq_nonneg (5 * ((T 0 4 + T 1 4) - ((T 0 2 + T 1 2) + (T 0 3 + T 1 3) + (T 0 4 + T 1 4) + (T 0 5 + T 1 5)) / 4) + 4 * (6 / 7 * (((T 2 4 + 1 / 3) + (T 3 4 + 1 / 3) + (T 4 5 + 1 / 3)) - (((T 2 3 + 1 / 3) + (T 2 4 + 1 / 3) + (T 2 5 + 1 / 3)) + ((T 2 3 + 1 / 3) + (T 3 4 + 1 / 3) + (T 3 5 + 1 / 3)) + ((T 2 4 + 1 / 3) + (T 3 4 + 1 / 3) + (T 4 5 + 1 / 3)) + ((T 2 5 + 1 / 3) + (T 3 5 + 1 / 3) + (T 4 5 + 1 / 3))) / 4))),
    sq_nonneg (5 * ((T 0 5 + T 1 5) - ((T 0 2 + T 1 2) + (T 0 3 + T 1 3) + (T 0 4 + T 1 4) + (T 0 5 + T 1 5)) / 4) + 4 * (6 / 7 * (((T 2 5 + 1 / 3) + (T 3 5 + 1 / 3) + (T 4 5 + 1 / 3)) - (((T 2 3 + 1 / 3) + (T 2 4 + 1 / 3) + (T 2 5 + 1 / 3)) + ((T 2 3 + 1 / 3) + (T 3 4 + 1 / 3) + (T 3 5 + 1 / 3)) + ((T 2 4 + 1 / 3) + (T 3 4 + 1 / 3) + (T 4 5 + 1 / 3)) + ((T 2 5 + 1 / 3) + (T 3 5 + 1 / 3) + (T 4 5 + 1 / 3))) / 4))),
    sq_nonneg ((T 2 3 + 1 / 3) + (T 4 5 + 1 / 3)),
    sq_nonneg ((T 2 4 + 1 / 3) + (T 3 5 + 1 / 3)),
    sq_nonneg ((T 2 5 + 1 / 3) + (T 3 4 + 1 / 3))]

/-- **The Taylor expansion of the energy at the configuration A.** -/
theorem energy_A {T : Fin 6 → Fin 6 → ℝ} (h : NearA T) :
    13 / 2 + 3 / 20 * Q6 T 1 1 (7 / 6) (7 / 6) (7 / 6) (7 / 6) + 1 / 1344 * Q6 T 0 0 1 1 1 1
        - 7 / 80 * Q6 T 1 1 (-6 / 7) (-6 / 7) (-6 / 7) (-6 / 7)
        + 1 / 16 * pA T + 10 / 21 * cA T + 135 / 664 * rA T
      ≤ pot (T 0 1) + pot (T 0 2) + pot (T 0 3) + pot (T 0 4) + pot (T 0 5) + pot (T 1 2) + pot (T 1 3)
        + pot (T 1 4) + pot (T 1 5) + pot (T 2 3) + pot (T 2 4) + pot (T 2 5) + pot (T 3 4) + pot (T 3 5)
        + pot (T 4 5) := by
  obtain ⟨h01lo, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, hS⟩ := h
  have p01 := pot_ge_neg_one h01lo h01
  have p02 := pot_ge_zero' h02
  have p03 := pot_ge_zero' h03
  have p04 := pot_ge_zero' h04
  have p05 := pot_ge_zero' h05
  have p12 := pot_ge_zero' h12
  have p13 := pot_ge_zero' h13
  have p14 := pot_ge_zero' h14
  have p15 := pot_ge_zero' h15
  have p23 := pot_ge_third h23
  have p24 := pot_ge_third h24
  have p25 := pot_ge_third h25
  have p34 := pot_ge_third h34
  have p35 := pot_ge_third h35
  have p45 := pot_ge_third h45
  unfold Q6 pA cA rA
  linarith only [p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]

/-- **The local theorem at the configuration A.** -/
theorem local_A {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (h : NearA (ip x)) :
    13 / 2 + 1 / 50 * devA (ip x) ≤ energy x := by
  have hE := energy_A h
  rw [← energy_eq' hu] at hE
  have hp1 := Q6_nonneg hu 1 1 (7 / 6) (7 / 6) (7 / 6) (7 / 6)
  have hp2 := Q6_nonneg hu 0 0 1 1 1 1
  -- the four difference vectors span the space
  have e : ∀ c0 c1 c2 c3 : ℝ, c0 • (x 0 - x 1) + c1 • (x 2 - x 5) + c2 • (x 3 - x 5) + c3 • (x 4 - x 5)
      = c0 • x 0 + (-c0) • x 1 + c1 • x 2 + c2 • x 3 + c3 • x 4 + (-c1 - c2 - c3) • x 5 := by
    intro c0 c1 c2 c3
    module
  have hinj : ∀ c0 c1 c2 c3 : ℝ,
      c0 • (x 0 - x 1) + c1 • (x 2 - x 5) + c2 • (x 3 - x 5) + c3 • (x 4 - x 5) = 0
        → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h0
    have hq := norm_sq_eq_Q6 hu c0 (-c0) c1 c2 c3 (-c1 - c2 - c3)
    rw [← e, h0, norm_zero] at hq
    have hl := gramA_lower h c0 c1 c2 c3
    rw [← hq] at hl
    have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
      pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
    have q0 := sq_nonneg c0
    have q1 := sq_nonneg c1
    have q2 := sq_nonneg c2
    have q3 := sq_nonneg c3
    have q4 := sq_nonneg (-c1 - c2 - c3)
    exact ⟨z c0 (by linarith only [hl, q0, q1, q2, q3, q4]), z c1 (by linarith only [hl, q0, q1, q2, q3, q4]),
      z c2 (by linarith only [hl, q0, q1, q2, q3, q4]), z c3 (by linarith only [hl, q0, q1, q2, q3, q4])⟩
  obtain ⟨c0, c1, c2, c3, hc⟩ := exists_comb4 _ _ _ _ hinj
    ((1 : ℝ) • x 0 + (1 : ℝ) • x 1 + (-6 / 7 : ℝ) • x 2 + (-6 / 7 : ℝ) • x 3 + (-6 / 7 : ℝ) • x 4
      + (-6 / 7 : ℝ) • x 5)
  rw [e] at hc
  -- the three expressions for the square of the norm of `w`
  have hW := norm_sq_eq_Q6 hu 1 1 (-6 / 7) (-6 / 7) (-6 / 7) (-6 / 7)
  have hQ := norm_sq_eq_Q6 hu c0 (-c0) c1 c2 c3 (-c1 - c2 - c3)
  have hB := inner_eq_B6 hu c0 (-c0) c1 c2 c3 (-c1 - c2 - c3) 1 1 (-6 / 7) (-6 / 7) (-6 / 7) (-6 / 7)
  rw [hc] at hQ hB
  rw [real_inner_self_eq_norm_sq] at hB
  have key := wbound_A h hQ hB
  have hz := zA_le (ip x)
  have hpn := pA_nonneg (ip x)
  have hcn := cA_nonneg (ip x)
  have hrn := rA_nonneg (ip x)
  unfold devA
  linarith only [hE, hp1, hp2, hW, key, hz, hpn, hcn, hrn]

/-- If the sum of the squares of the deviations vanishes, then the inner products are those of the
configuration A. -/
theorem eq_of_devA {T : Fin 6 → Fin 6 → ℝ} (h : devA T ≤ 0) :
    T 0 1 = -1 ∧ T 0 2 = 0 ∧ T 0 3 = 0 ∧ T 0 4 = 0 ∧ T 0 5 = 0 ∧ T 1 2 = 0 ∧ T 1 3 = 0 ∧ T 1 4 = 0 ∧ T 1 5 = 0 ∧ T 2 3 = -1 / 3 ∧ T 2 4 = -1 / 3 ∧ T 2 5 = -1 / 3 ∧ T 3 4 = -1 / 3 ∧ T 3 5 = -1 / 3 ∧ T 4 5 = -1 / 3 := by
  unfold devA pA cA rA at h
  have q01 := sq_nonneg (T 0 1 + 1)
  have q02 := sq_nonneg (T 0 2)
  have q03 := sq_nonneg (T 0 3)
  have q04 := sq_nonneg (T 0 4)
  have q05 := sq_nonneg (T 0 5)
  have q12 := sq_nonneg (T 1 2)
  have q13 := sq_nonneg (T 1 3)
  have q14 := sq_nonneg (T 1 4)
  have q15 := sq_nonneg (T 1 5)
  have q23 := sq_nonneg (T 2 3 + 1 / 3)
  have q24 := sq_nonneg (T 2 4 + 1 / 3)
  have q25 := sq_nonneg (T 2 5 + 1 / 3)
  have q34 := sq_nonneg (T 3 4 + 1 / 3)
  have q35 := sq_nonneg (T 3 5 + 1 / 3)
  have q45 := sq_nonneg (T 4 5 + 1 / 3)
  have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
    pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := z (T 0 1 + 1) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 0 2) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 0 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 0 4) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 0 5) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 1 2) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 1 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 1 4) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 1 5) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 2 3 + 1 / 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 2 4 + 1 / 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 2 5 + 1 / 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 3 4 + 1 / 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 3 5 + 1 / 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]
  · have := z (T 4 5 + 1 / 3) (by linarith only [h, q01, q02, q03, q04, q05, q12, q13, q14, q15, q23, q24, q25, q34, q35, q45])
    linarith only [this]

/-- info: 'S3N6.local_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_A

end S3N6
