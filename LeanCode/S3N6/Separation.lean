module

public import CAP.Schema.LP.Sphere3

/-!
# Separation: a configuration with two close points has an energy above `13 / 2`

This is the first step of the proof (Section 2.1 of `AnalyticArguments`). Let

  `g = g0 U 0 + g1 U 1 + g2 U 2`,
  `g0 = 9386339069271441 / 17179869184000000`, `g1 = 122218551233 / 549755813888`,
  `g2 = 163025637779 / 3298534883328`,   `χ = 715942981937847 / 8589934592000000`,   `T = 17 / 50`,

with the Chebyshev polynomials `U k` of the second kind. This is the polynomial of the certificate
`LP_N6.json` of the source (there in the basis `U k / (k + 1)`), and `χ` is `13 / 2 - Λ + 10⁻⁶`, where
`Λ = (36 g0 - 6 g (1)) / 2` is the linear programming bound of `g`.

* `sep_h_nonneg`: `h (t) = 1 - (2 - 2 t) g (t) ≥ 0` on `[-1, 1]`. The certificate is the identity
  `K h = A (1 + t) (10⁶ t + 124533)² + (1 - t) (15625 (u t + v)² + C)` with positive integers
  `K`, `A`, `u`, `v`, `C`, which `ring` verifies.
* `sep_hchi_nonneg`: `h_χ (t) = 1 - (2 - 2 t) (g (t) + χ) ≥ 0` on `[T, 1]`: the Bernstein coefficients
  of `h_χ` on this interval are positive; the identity between the two polynomials is verified by `ring`.
* `separation_bound`: six distinct points of the unit sphere of `ℝ⁴` with a pair of inner product at least
  `T` have the energy at least `13 / 2 + 10⁻⁶`.
* `separation`: if the energy is at most `13 / 2`, then all inner products of distinct points are below `T`.

The schema theorem is `CAP.LP.lp_marked`. The numbers are computed by `Certificates/Source/convert/sepcert.py`.
-/

@[expose] public section

namespace S3N6

open Finset

/-- The polynomial `g` of the separation certificate. -/
noncomputable def sepG (t : ℝ) : ℝ :=
  CAP.LP.gpoly (9386339069271441 / 17179869184000000) (122218551233 / 549755813888)
    (163025637779 / 3298534883328) 0 t

/-- The number `χ` of the separation certificate. -/
noncomputable def sepChi : ℝ := 715942981937847 / 8589934592000000

/-- `h ≥ 0` on `[-1, 1]`. -/
theorem sep_h_nonneg {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : 0 ≤ 1 - (2 - 2 * t) * sepG t := by
  have key : 12091024055793468458024088363683404578816000000 * (1 - (2 - 2 * t) * sepG t)
      = 4780669055443285039562883072000000 * (1 + t) * (1000000 * t + 124533) ^ 2
        + (1 - t) * (15625 * (742057502183331338 * t + 537745948217688789) ^ 2
            + 16363290490811214523398981921259735642007) := by
    unfold sepG CAP.LP.gpoly
    ring
  have ha : (0 : ℝ) ≤ 1 + t := by linarith
  have hb : (0 : ℝ) ≤ 1 - t := by linarith
  have h : 0 ≤ 12091024055793468458024088363683404578816000000 * (1 - (2 - 2 * t) * sepG t) := by
    rw [key]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _))
      (mul_nonneg hb (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
  exact nonneg_of_mul_nonneg_right h (by norm_num)

/-- A polynomial of degree three with nonnegative Bernstein coefficients is nonnegative. -/
theorem bernstein3_nonneg {b0 b1 b2 b3 a b : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ b0 * b ^ 3 + 3 * b1 * a * b ^ 2 + 3 * b2 * a ^ 2 * b + b3 * a ^ 3 := by
  positivity

/-- `h_χ ≥ 0` on `[T, 1]`. -/
theorem sep_hchi_nonneg {t : ℝ} (h1 : 17 / 50 ≤ t) (h2 : t ≤ 1) :
    0 ≤ 1 - (2 - 2 * t) * (sepG t + sepChi) := by
  have ha : (0 : ℝ) ≤ 50 * t - 17 := by linarith
  have hb : (0 : ℝ) ≤ 50 - 50 * t := by linarith
  have key : 85899345920000000 * 33 ^ 3 * (1 - (2 - 2 * t) * (sepG t + sepChi))
      = 370622676956579 * (50 - 50 * t) ^ 3
        + 3 * 14435426197795606 * (50 * t - 17) * (50 - 50 * t) ^ 2
        + 3 * 39690193753885678 * (50 * t - 17) ^ 2 * (50 - 50 * t)
        + 85899345920000000 * (50 * t - 17) ^ 3 := by
    unfold sepG sepChi CAP.LP.gpoly
    ring
  have h : 0 ≤ 85899345920000000 * 33 ^ 3 * (1 - (2 - 2 * t) * (sepG t + sepChi)) := by
    rw [key]
    exact bernstein3_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  exact nonneg_of_mul_nonneg_right h (by norm_num)

/-- **The bound of the separation certificate.** -/
theorem separation_bound {x : Fin 6 → EuclideanSpace ℝ (Fin 4)} (hu : ∀ i, ‖x i‖ = 1)
    (hx : Function.Injective x) {i j : Fin 6} (hij : i ≠ j) (h : (17 : ℝ) / 50 ≤ inner ℝ (x i) (x j)) :
    (6500001 : ℝ) / 1000000 ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2 := by
  have hb := CAP.LP.lp_marked x hu hx (g0 := 9386339069271441 / 17179869184000000)
    (g1 := 122218551233 / 549755813888) (g2 := 163025637779 / 3298534883328) (g3 := 0) (χ := sepChi)
    (T := 17 / 50) (by norm_num) (by norm_num) (by norm_num) (fun t h1 h2 => sep_h_nonneg h1 h2)
    (fun t h1 h2 => sep_hchi_nonneg h1 h2) hij h
  have e : (((6 : ℕ) : ℝ) ^ 2 * (9386339069271441 / 17179869184000000)
      - ((6 : ℕ) : ℝ) * CAP.LP.gpoly (9386339069271441 / 17179869184000000) (122218551233 / 549755813888)
          (163025637779 / 3298534883328) 0 1) / 2 + sepChi = 6500001 / 1000000 := by
    rw [CAP.LP.gpoly_one]
    unfold sepChi
    norm_num
  rw [e] at hb
  exact hb

/-- **Separation.** If the energy of six distinct points of the unit sphere of `ℝ⁴` is at most `13 / 2`,
then the inner product of every two distinct points is below `17 / 50`. -/
theorem separation {x : Fin 6 → EuclideanSpace ℝ (Fin 4)} (hu : ∀ i, ‖x i‖ = 1) (hx : Function.Injective x)
    (hE : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2 ≤ (13 : ℝ) / 2) {i j : Fin 6}
    (hij : i ≠ j) : inner ℝ (x i) (x j) < (17 : ℝ) / 50 := by
  by_contra hcon
  have h := separation_bound hu hx hij (not_lt.mp hcon)
  have hlt : (13 : ℝ) / 2 < 6500001 / 1000000 := by norm_num
  linarith

/-- info: 'S3N6.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S3N6.separation

end S3N6
