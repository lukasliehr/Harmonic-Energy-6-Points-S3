module

public import S3N6.Linear

/-!
# The local theorem at the configuration B

The configuration B consists of two equilateral triangles on orthogonal great circles: the inner products
are `-1 / 2` for two points of the same triangle and `0` otherwise. Here the triangles have the labels
`0, 1, 2` and `3, 4, 5`.

`local_B`: let `x` be six points of the unit sphere of `ℝ⁴` whose inner products differ by at most `1 / 40`
from those of B (`NearB`). Then

  `energy x ≥ 13 / 2 + (1 / 200) * devB`,

where `devB` is the sum of the squares of the fifteen deviations. So `energy x ≥ 13 / 2`, and equality
holds only if all inner products are those of B (`eq_of_devB`).

The proof (Section 3.4 of `AnalyticArguments`), with the deviations `Δ i j`:

* The potential satisfies `pot t ≥ pot a + pot' a (t - a) + κ (t - a) ^ 2` near `a = -1 / 2` and near
  `a = 0`, with `κ = 80 / 549` and `κ = 20 / 41` (`pot_ge_half`, `pot_ge_zero`, from the exact remainder).
* The linear terms add up to `(13 / 72) |w₊|² - (5 / 72) |w₋|²` with `w₊ = ∑ x i` and
  `w₋ = x 0 + x 1 + x 2 - x 3 - x 4 - x 5` (`energy_B`).
* The four vectors `x 0 - x 2`, `x 1 - x 2`, `x 3 - x 5`, `x 4 - x 5` span `ℝ⁴`, since the quadratic form of
  the Gram matrix is at least `11 / 8` times the square of the norm on the coefficient vectors `g` whose
  sums over the two triangles vanish (`gramB_lower`). So `w₋ = ∑ g i • x i` for such a `g`, and with
  `d i = ⟪x i, w₋⟫` this gives `(11 / 8) |w₋|² ≤ |p|²`, where `p` arises from `d` by subtracting the mean
  over each triangle (`wminus_bound_B`); `d` is a linear function of the deviations.
* `|p|² ≤ (11 / 4) ∑ same Δ² + (66 / 7) ∑ cross Δ²` (`pB_le`).
-/

@[expose] public section

namespace S3N6

/-- The inner products `T i j`, `i < j`, differ by at most `1 / 40` from those of the configuration B with
the triangles `0, 1, 2` and `3, 4, 5`. -/
structure NearB (T : Fin 6 → Fin 6 → ℝ) : Prop where
  h01 : |T 0 1 + 1 / 2| ≤ 1 / 40
  h02 : |T 0 2 + 1 / 2| ≤ 1 / 40
  h12 : |T 1 2 + 1 / 2| ≤ 1 / 40
  h34 : |T 3 4 + 1 / 2| ≤ 1 / 40
  h35 : |T 3 5 + 1 / 2| ≤ 1 / 40
  h45 : |T 4 5 + 1 / 2| ≤ 1 / 40
  h03 : |T 0 3| ≤ 1 / 40
  h04 : |T 0 4| ≤ 1 / 40
  h05 : |T 0 5| ≤ 1 / 40
  h13 : |T 1 3| ≤ 1 / 40
  h14 : |T 1 4| ≤ 1 / 40
  h15 : |T 1 5| ≤ 1 / 40
  h23 : |T 2 3| ≤ 1 / 40
  h24 : |T 2 4| ≤ 1 / 40
  h25 : |T 2 5| ≤ 1 / 40

/-- The sum of the squares of the deviations for the pairs of the same triangle. -/
noncomputable def sB (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (T 0 1 + 1 / 2) ^ 2 + (T 0 2 + 1 / 2) ^ 2 + (T 1 2 + 1 / 2) ^ 2 + (T 3 4 + 1 / 2) ^ 2 + (T 3 5 + 1 / 2) ^ 2
    + (T 4 5 + 1 / 2) ^ 2

/-- The sum of the squares of the deviations for the pairs of different triangles. -/
noncomputable def cB (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  T 0 3 ^ 2 + T 0 4 ^ 2 + T 0 5 ^ 2 + T 1 3 ^ 2 + T 1 4 ^ 2 + T 1 5 ^ 2 + T 2 3 ^ 2 + T 2 4 ^ 2 + T 2 5 ^ 2

/-- The sum of the squares of the deviations of the inner products from those of the configuration B. -/
noncomputable def devB (T : Fin 6 → Fin 6 → ℝ) : ℝ := sB T + cB T

theorem sB_nonneg (T : Fin 6 → Fin 6 → ℝ) : 0 ≤ sB T := by
  unfold sB
  positivity

theorem cB_nonneg (T : Fin 6 → Fin 6 → ℝ) : 0 ≤ cB T := by
  unfold cB
  positivity

/-- The potential near `-1 / 2`. -/
theorem pot_ge_half {t : ℝ} (h : |t + 1 / 2| ≤ 1 / 40) :
    1 / 3 + 2 / 9 * (t + 1 / 2) + 80 / 549 * (t + 1 / 2) ^ 2 ≤ pot t := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : (0 : ℝ) ≤ (t + 1 / 2) ^ 2 * (4 / 549 + 160 / 549 * (t + 1 / 2)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h3]

/-- The potential near `0`. -/
theorem pot_ge_zero {t : ℝ} (h : |t| ≤ 1 / 40) : 1 / 2 + 1 / 2 * t + 20 / 41 * t ^ 2 ≤ pot t := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : (0 : ℝ) ≤ t ^ 2 * (1 + 40 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold pot
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h3]

/-- **The quadratic form of the Gram matrix on the coefficient vectors whose sums over the two triangles
vanish.** -/
theorem gramB_lower {T : Fin 6 → Fin 6 → ℝ} (h : NearB T) (g0 g1 g3 g4 : ℝ) :
    11 / 8 * (g0 ^ 2 + g1 ^ 2 + (-g0 - g1) ^ 2 + g3 ^ 2 + g4 ^ 2 + (-g3 - g4) ^ 2)
      ≤ Q6 T g0 g1 (-g0 - g1) g3 g4 (-g3 - g4) := by
  obtain ⟨h01, h02, h12, h34, h35, h45, h03, h04, h05, h13, h14, h15, h23, h24, h25⟩ := h
  have e01 := prod_bound (p := g0) (q := g1) h01
  have e02 := prod_bound (p := g0) (q := (-g0 - g1)) h02
  have e03 := prod_bound (p := g0) (q := g3) h03
  have e04 := prod_bound (p := g0) (q := g4) h04
  have e05 := prod_bound (p := g0) (q := (-g3 - g4)) h05
  have e12 := prod_bound (p := g1) (q := (-g0 - g1)) h12
  have e13 := prod_bound (p := g1) (q := g3) h13
  have e14 := prod_bound (p := g1) (q := g4) h14
  have e15 := prod_bound (p := g1) (q := (-g3 - g4)) h15
  have e23 := prod_bound (p := (-g0 - g1)) (q := g3) h23
  have e24 := prod_bound (p := (-g0 - g1)) (q := g4) h24
  have e25 := prod_bound (p := (-g0 - g1)) (q := (-g3 - g4)) h25
  have e34 := prod_bound (p := g3) (q := g4) h34
  have e35 := prod_bound (p := g3) (q := (-g3 - g4)) h35
  have e45 := prod_bound (p := g4) (q := (-g3 - g4)) h45
  unfold Q6
  linarith only [e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45]

/-- The entry `0` of the vector `d`: the inner product of the point `0` with `w₋`, in terms of the deviations. -/
noncomputable def dB0 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 1 + 1 / 2) + (T 0 2 + 1 / 2) - (T 0 3 + T 0 4 + T 0 5)

/-- The entry `1` of the vector `d`: the inner product of the point `1` with `w₋`, in terms of the deviations. -/
noncomputable def dB1 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 1 + 1 / 2) + (T 1 2 + 1 / 2) - (T 1 3 + T 1 4 + T 1 5)

/-- The entry `2` of the vector `d`: the inner product of the point `2` with `w₋`, in terms of the deviations. -/
noncomputable def dB2 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 2 + 1 / 2) + (T 1 2 + 1 / 2) - (T 2 3 + T 2 4 + T 2 5)

/-- The entry `3` of the vector `d`: the inner product of the point `3` with `w₋`, in terms of the deviations. -/
noncomputable def dB3 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 3 + T 1 3 + T 2 3) - ((T 3 4 + 1 / 2) + (T 3 5 + 1 / 2))

/-- The entry `4` of the vector `d`: the inner product of the point `4` with `w₋`, in terms of the deviations. -/
noncomputable def dB4 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 4 + T 1 4 + T 2 4) - ((T 3 4 + 1 / 2) + (T 4 5 + 1 / 2))

/-- The entry `5` of the vector `d`: the inner product of the point `5` with `w₋`, in terms of the deviations. -/
noncomputable def dB5 (T : Fin 6 → Fin 6 → ℝ) : ℝ := (T 0 5 + T 1 5 + T 2 5) - ((T 3 5 + 1 / 2) + (T 4 5 + 1 / 2))

/-- The square of the norm of the vector `p`: the vector `d` minus its means over the two triangles. -/
noncomputable def pB (T : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (dB0 T - (dB0 T + dB1 T + dB2 T) / 3) ^ 2 + (dB1 T - (dB0 T + dB1 T + dB2 T) / 3) ^ 2
    + (dB2 T - (dB0 T + dB1 T + dB2 T) / 3) ^ 2 + (dB3 T - (dB3 T + dB4 T + dB5 T) / 3) ^ 2
    + (dB4 T - (dB3 T + dB4 T + dB5 T) / 3) ^ 2 + (dB5 T - (dB3 T + dB4 T + dB5 T) / 3) ^ 2

/-- **The bound for `|w₋|²`.** If `W` is the value of the quadratic form of the Gram matrix at a coefficient
vector `g` whose sums over the two triangles vanish, and also the value of the bilinear form at `g` and
`(1, 1, 1, -1, -1, -1)`, then `(11 / 8) W ≤ |p|²`. -/
theorem wminus_bound_B {T : Fin 6 → Fin 6 → ℝ} (h : NearB T) {g0 g1 g3 g4 W : ℝ}
    (hQ : W = Q6 T g0 g1 (-g0 - g1) g3 g4 (-g3 - g4))
    (hB : W = B6 T g0 g1 (-g0 - g1) g3 g4 (-g3 - g4) 1 1 1 (-1) (-1) (-1)) :
    11 / 8 * W ≤ pB T := by
  have h1 := gramB_lower h g0 g1 g3 g4
  rw [← hQ] at h1
  unfold B6 at hB
  have s0 := sq_nonneg (11 / 8 * g0 - (dB0 T - (dB0 T + dB1 T + dB2 T) / 3))
  have s1 := sq_nonneg (11 / 8 * g1 - (dB1 T - (dB0 T + dB1 T + dB2 T) / 3))
  have s2 := sq_nonneg (11 / 8 * (-g0 - g1) - (dB2 T - (dB0 T + dB1 T + dB2 T) / 3))
  have s3 := sq_nonneg (11 / 8 * g3 - (dB3 T - (dB3 T + dB4 T + dB5 T) / 3))
  have s4 := sq_nonneg (11 / 8 * g4 - (dB4 T - (dB3 T + dB4 T + dB5 T) / 3))
  have s5 := sq_nonneg (11 / 8 * (-g3 - g4) - (dB5 T - (dB3 T + dB4 T + dB5 T) / 3))
  unfold pB
  unfold dB0 dB1 dB2 dB3 dB4 dB5 at *
  linarith only [h1, hB, s0, s1, s2, s3, s4, s5]

/-- `|p|²` in terms of the squares of the deviations. -/
theorem pB_le (T : Fin 6 → Fin 6 → ℝ) : pB T ≤ 11 / 4 * sB T + 66 / 7 * cB T := by
  unfold pB dB0 dB1 dB2 dB3 dB4 dB5 sB cB
  linarith only [sq_nonneg (7 * (((T 0 1 + 1 / 2) + (T 0 2 + 1 / 2) - 2 * (T 1 2 + 1 / 2)) / 3) + 4 * ((T 0 3 + T 0 4 + T 0 5) - ((T 0 3 + T 0 4 + T 0 5) + (T 1 3 + T 1 4 + T 1 5) + (T 2 3 + T 2 4 + T 2 5)) / 3)),
    sq_nonneg (7 * (((T 0 1 + 1 / 2) + (T 1 2 + 1 / 2) - 2 * (T 0 2 + 1 / 2)) / 3) + 4 * ((T 1 3 + T 1 4 + T 1 5) - ((T 0 3 + T 0 4 + T 0 5) + (T 1 3 + T 1 4 + T 1 5) + (T 2 3 + T 2 4 + T 2 5)) / 3)),
    sq_nonneg (7 * (((T 0 2 + 1 / 2) + (T 1 2 + 1 / 2) - 2 * (T 0 1 + 1 / 2)) / 3) + 4 * ((T 2 3 + T 2 4 + T 2 5) - ((T 0 3 + T 0 4 + T 0 5) + (T 1 3 + T 1 4 + T 1 5) + (T 2 3 + T 2 4 + T 2 5)) / 3)),
    sq_nonneg (7 * (((T 3 4 + 1 / 2) + (T 3 5 + 1 / 2) - 2 * (T 4 5 + 1 / 2)) / 3) + 4 * ((T 0 3 + T 1 3 + T 2 3) - ((T 0 3 + T 1 3 + T 2 3) + (T 0 4 + T 1 4 + T 2 4) + (T 0 5 + T 1 5 + T 2 5)) / 3)),
    sq_nonneg (7 * (((T 3 4 + 1 / 2) + (T 4 5 + 1 / 2) - 2 * (T 3 5 + 1 / 2)) / 3) + 4 * ((T 0 4 + T 1 4 + T 2 4) - ((T 0 3 + T 1 3 + T 2 3) + (T 0 4 + T 1 4 + T 2 4) + (T 0 5 + T 1 5 + T 2 5)) / 3)),
    sq_nonneg (7 * (((T 3 5 + 1 / 2) + (T 4 5 + 1 / 2) - 2 * (T 3 4 + 1 / 2)) / 3) + 4 * ((T 0 5 + T 1 5 + T 2 5) - ((T 0 3 + T 1 3 + T 2 3) + (T 0 4 + T 1 4 + T 2 4) + (T 0 5 + T 1 5 + T 2 5)) / 3)),
    sq_nonneg ((T 0 1 + 1 / 2) + (T 0 2 + 1 / 2) + (T 1 2 + 1 / 2)),
    sq_nonneg ((T 3 4 + 1 / 2) + (T 3 5 + 1 / 2) + (T 4 5 + 1 / 2)),
    sq_nonneg ((T 0 3 + T 0 4 + T 0 5) + (T 1 3 + T 1 4 + T 1 5) + (T 2 3 + T 2 4 + T 2 5)),
    sq_nonneg ((T 0 3 + T 1 3 + T 2 3) + (T 0 4 + T 1 4 + T 2 4) + (T 0 5 + T 1 5 + T 2 5)),
    sq_nonneg (T 0 3 - T 0 4),
    sq_nonneg (T 0 3 - T 0 5),
    sq_nonneg (T 0 4 - T 0 5),
    sq_nonneg (T 1 3 - T 1 4),
    sq_nonneg (T 1 3 - T 1 5),
    sq_nonneg (T 1 4 - T 1 5),
    sq_nonneg (T 2 3 - T 2 4),
    sq_nonneg (T 2 3 - T 2 5),
    sq_nonneg (T 2 4 - T 2 5),
    sq_nonneg (T 0 3 - T 1 3),
    sq_nonneg (T 0 3 - T 2 3),
    sq_nonneg (T 1 3 - T 2 3),
    sq_nonneg (T 0 4 - T 1 4),
    sq_nonneg (T 0 4 - T 2 4),
    sq_nonneg (T 1 4 - T 2 4),
    sq_nonneg (T 0 5 - T 1 5),
    sq_nonneg (T 0 5 - T 2 5),
    sq_nonneg (T 1 5 - T 2 5)]

/-- **The Taylor expansion of the energy at the configuration B.** -/
theorem energy_B {T : Fin 6 → Fin 6 → ℝ} (h : NearB T) :
    13 / 2 + 13 / 72 * Q6 T 1 1 1 1 1 1 - 5 / 72 * Q6 T 1 1 1 (-1) (-1) (-1) + 80 / 549 * sB T
        + 20 / 41 * cB T
      ≤ pot (T 0 1) + pot (T 0 2) + pot (T 0 3) + pot (T 0 4) + pot (T 0 5) + pot (T 1 2) + pot (T 1 3)
        + pot (T 1 4) + pot (T 1 5) + pot (T 2 3) + pot (T 2 4) + pot (T 2 5) + pot (T 3 4) + pot (T 3 5)
        + pot (T 4 5) := by
  obtain ⟨h01, h02, h12, h34, h35, h45, h03, h04, h05, h13, h14, h15, h23, h24, h25⟩ := h
  have p01 := pot_ge_half h01
  have p02 := pot_ge_half h02
  have p03 := pot_ge_zero h03
  have p04 := pot_ge_zero h04
  have p05 := pot_ge_zero h05
  have p12 := pot_ge_half h12
  have p13 := pot_ge_zero h13
  have p14 := pot_ge_zero h14
  have p15 := pot_ge_zero h15
  have p23 := pot_ge_zero h23
  have p24 := pot_ge_zero h24
  have p25 := pot_ge_zero h25
  have p34 := pot_ge_half h34
  have p35 := pot_ge_half h35
  have p45 := pot_ge_half h45
  unfold Q6 sB cB
  linarith only [p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]

/-- **The local theorem at the configuration B.** -/
theorem local_B {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (h : NearB (ip x)) :
    13 / 2 + 1 / 200 * devB (ip x) ≤ energy x := by
  have hE := energy_B h
  rw [← energy_eq' hu] at hE
  have hplus := Q6_nonneg hu 1 1 1 1 1 1
  -- the four difference vectors span the space
  have e : ∀ c0 c1 c2 c3 : ℝ, c0 • (x 0 - x 2) + c1 • (x 1 - x 2) + c2 • (x 3 - x 5) + c3 • (x 4 - x 5)
      = c0 • x 0 + c1 • x 1 + (-c0 - c1) • x 2 + c2 • x 3 + c3 • x 4 + (-c2 - c3) • x 5 := by
    intro c0 c1 c2 c3
    module
  have hinj : ∀ c0 c1 c2 c3 : ℝ,
      c0 • (x 0 - x 2) + c1 • (x 1 - x 2) + c2 • (x 3 - x 5) + c3 • (x 4 - x 5) = 0
        → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h0
    have hq := norm_sq_eq_Q6 hu c0 c1 (-c0 - c1) c2 c3 (-c2 - c3)
    rw [← e, h0, norm_zero] at hq
    have hl := gramB_lower h c0 c1 c2 c3
    rw [← hq] at hl
    have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
      pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
    have q0 := sq_nonneg c0
    have q1 := sq_nonneg c1
    have q2 := sq_nonneg c2
    have q3 := sq_nonneg c3
    have q4 := sq_nonneg (-c0 - c1)
    have q5 := sq_nonneg (-c2 - c3)
    exact ⟨z c0 (by linarith only [hl, q0, q1, q2, q3, q4, q5]), z c1 (by linarith only [hl, q0, q1, q2, q3, q4, q5]),
      z c2 (by linarith only [hl, q0, q1, q2, q3, q4, q5]), z c3 (by linarith only [hl, q0, q1, q2, q3, q4, q5])⟩
  obtain ⟨c0, c1, c2, c3, hc⟩ := exists_comb4 _ _ _ _ hinj
    ((1 : ℝ) • x 0 + (1 : ℝ) • x 1 + (1 : ℝ) • x 2 + (-1 : ℝ) • x 3 + (-1 : ℝ) • x 4 + (-1 : ℝ) • x 5)
  rw [e] at hc
  -- the three expressions for the square of the norm of `w₋`
  have hW := norm_sq_eq_Q6 hu 1 1 1 (-1) (-1) (-1)
  have hQ := norm_sq_eq_Q6 hu c0 c1 (-c0 - c1) c2 c3 (-c2 - c3)
  have hB := inner_eq_B6 hu c0 c1 (-c0 - c1) c2 c3 (-c2 - c3) 1 1 1 (-1) (-1) (-1)
  rw [hc] at hQ hB
  rw [real_inner_self_eq_norm_sq] at hB
  have key := wminus_bound_B h hQ hB
  have hp := pB_le (ip x)
  have hs := sB_nonneg (ip x)
  have hcn := cB_nonneg (ip x)
  unfold devB
  linarith only [hE, hplus, hW, key, hp, hs, hcn]

/-- If the sum of the squares of the deviations vanishes, then the inner products are those of the
configuration B. -/
theorem eq_of_devB {T : Fin 6 → Fin 6 → ℝ} (h : devB T ≤ 0) :
    T 0 1 = -1 / 2 ∧ T 0 2 = -1 / 2 ∧ T 0 3 = 0 ∧ T 0 4 = 0 ∧ T 0 5 = 0 ∧ T 1 2 = -1 / 2 ∧ T 1 3 = 0 ∧ T 1 4 = 0 ∧ T 1 5 = 0 ∧ T 2 3 = 0 ∧ T 2 4 = 0 ∧ T 2 5 = 0 ∧ T 3 4 = -1 / 2 ∧ T 3 5 = -1 / 2 ∧ T 4 5 = -1 / 2 := by
  unfold devB sB cB at h
  have q01 := sq_nonneg ((T 0 1 + 1 / 2))
  have q02 := sq_nonneg ((T 0 2 + 1 / 2))
  have q12 := sq_nonneg ((T 1 2 + 1 / 2))
  have q34 := sq_nonneg ((T 3 4 + 1 / 2))
  have q35 := sq_nonneg ((T 3 5 + 1 / 2))
  have q45 := sq_nonneg ((T 4 5 + 1 / 2))
  have q03 := sq_nonneg (T 0 3)
  have q04 := sq_nonneg (T 0 4)
  have q05 := sq_nonneg (T 0 5)
  have q13 := sq_nonneg (T 1 3)
  have q14 := sq_nonneg (T 1 4)
  have q15 := sq_nonneg (T 1 5)
  have q23 := sq_nonneg (T 2 3)
  have q24 := sq_nonneg (T 2 4)
  have q25 := sq_nonneg (T 2 5)
  have z : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
    pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hy (sq_nonneg y))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := z ((T 0 1 + 1 / 2)) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z ((T 0 2 + 1 / 2)) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 0 3) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 0 4) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 0 5) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z ((T 1 2 + 1 / 2)) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 1 3) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 1 4) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 1 5) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 2 3) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 2 4) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z (T 2 5) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z ((T 3 4 + 1 / 2)) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z ((T 3 5 + 1 / 2)) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]
  · have := z ((T 4 5 + 1 / 2)) (by linarith only [h, q01, q02, q12, q34, q35, q45, q03, q04, q05, q13, q14, q15, q23, q24, q25])
    linarith only [this]

/-- info: 'S3N6.local_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_B

end S3N6
