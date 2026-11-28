module

public import S3N6
public import Certificates.Cells.CIS
public import Certificates.Cells.CII0S
public import Certificates.Cells.CII1S
public import Certificates.Cells.CII2S
public import Certificates.Cells.CII3S
public import Certificates.Cells.CIIIS
public import Certificates.Graph.G6

/-!
# The theorem for six points on the three-sphere

This file combines the theorems of the certificates with the analytic part of the proof.

* `cellI`, `cellII0`, …, `cellII3`, `cellIII`: the propositions `S3N6.CellI`, `S3N6.CellII` and `S3N6.CellIII`
  (`LeanCode/S3N6/Main.lean`) follow from the theorems `N6Cert.CI.bound`, …, `N6Cert.CIII.bound` of the six
  certificates. For this the claim of a certificate is compared with the hypotheses of the proposition,
  and the penalties of the certificate, which are polynomials with explicit coefficients at the scale
  `2 ^ 88` (the lemmas `pot00`, `pot01`, `pot11` of a certificate), are compared with the penalties of the
  proposition.
* `harmonic6`: the theorem `S3N6.Harmonic6`, by `S3N6.harmonic6_of_cells`, with the check
  `N6Cert.G6.graph_ok` of the graph lemma.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace N6A

open S3N6 Finset

theorem m01 : min (0 : ℕ) 1 = 0 := rfl

theorem M01 : max (0 : ℕ) 1 = 1 := rfl

/-- The penalty of cell I in the certificate, for one pair. -/
theorem penI_le (t : ℝ) : 1 / 201 * (t ^ 2 * (2 * t + 1) ^ 2)
    ≤ (1547425049106725343623905 * t ^ 2 + 6189700196426901374495620 * t ^ 3 + 6189700196426901374495620 * t ^ 4) / 2 ^ 88 := by
  have h : (0 : ℝ) ≤ t ^ 2 * (2 * t + 1) ^ 2 := by positivity
  have e : (1547425049106725343623905 * t ^ 2 + 6189700196426901374495620 * t ^ 3 + 6189700196426901374495620 * t ^ 4) / 2 ^ 88
      = (1547425049106725343623905 / 2 ^ 88 : ℝ) * (t ^ 2 * (2 * t + 1) ^ 2) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) h

/-- The statement of the certificate of cell I. -/
theorem cellI : CellI := by
  intro x hu hiv
  have hK : N6Cert.CI.claim.K 0 0 = ⟨0, 7, 10, 17, 0, 50⟩ := rfl
  have hC : CAP.Wsos.InClaim N6Cert.CI.params.q N6Cert.CI.cert N6Cert.CI.claim.K (fun _ : Fin 6 => 0) x := by
    refine inClaim1 rfl rfl hu fun i j hij => ?_
    rw [hK, ival_lo, ival_hi]
    norm_num
    obtain ⟨h1, h2⟩ := hiv i j hij
    exact ⟨by linarith, by linarith⟩
  have hb := N6Cert.CI.bound hC
  rw [sum_pairs] at hb
  simp only [min_self, max_self, N6Cert.CI.pot00] at hb
  have htp : ((N6Cert.CI.tp : ℕ) : ℝ) / ((N6Cert.CI.tq : ℕ) : ℝ) = 1624999419 / 250000000 := by
    norm_num [N6Cert.CI.tp, N6Cert.CI.tq]
  rw [htp] at hb
  rw [energy_eq' hu]
  unfold penI pot ip
  have p01 := penI_le (inner ℝ (x 0) (x 1))
  have p02 := penI_le (inner ℝ (x 0) (x 2))
  have p03 := penI_le (inner ℝ (x 0) (x 3))
  have p04 := penI_le (inner ℝ (x 0) (x 4))
  have p05 := penI_le (inner ℝ (x 0) (x 5))
  have p12 := penI_le (inner ℝ (x 1) (x 2))
  have p13 := penI_le (inner ℝ (x 1) (x 3))
  have p14 := penI_le (inner ℝ (x 1) (x 4))
  have p15 := penI_le (inner ℝ (x 1) (x 5))
  have p23 := penI_le (inner ℝ (x 2) (x 3))
  have p24 := penI_le (inner ℝ (x 2) (x 4))
  have p25 := penI_le (inner ℝ (x 2) (x 5))
  have p34 := penI_le (inner ℝ (x 3) (x 4))
  have p35 := penI_le (inner ℝ (x 3) (x 5))
  have p45 := penI_le (inner ℝ (x 4) (x 5))
  linarith only [hb, p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]

/-- The statement of the certificate of cell II0. -/
theorem cellII0 : CellII (-99 / 100) (-24 / 25) := by
  intro x hu hlo hhi hiv
  have hK00 : N6Cert.CII0.claim.K 0 0 = ⟨0, 99, 100, 0, 24, 25⟩ := rfl
  have hK01 : N6Cert.CII0.claim.K 0 1 = ⟨0, 99, 100, 17, 0, 50⟩ := rfl
  have hK11 : N6Cert.CII0.claim.K 1 1 = ⟨0, 99, 100, 17, 0, 50⟩ := rfl
  have hC : CAP.Wsos.InClaim N6Cert.CII0.params.q N6Cert.CII0.cert N6Cert.CII0.claim.K cls2 x := by
    refine inClaim2 rfl rfl rfl hu ?_ ?_ ?_
    · rw [hK00, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK01, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK11, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
  have hb := N6Cert.CII0.bound hC
  rw [sum_pairs] at hb
  simp only [cls2_0, cls2_1, cls2_2, cls2_3, cls2_4, cls2_5, min_self, max_self, m01, M01,
    N6Cert.CII0.pot00, N6Cert.CII0.pot01, N6Cert.CII0.pot11] at hb
  have htp : ((N6Cert.CII0.tp : ℕ) : ℝ) / ((N6Cert.CII0.tq : ℕ) : ℝ) = 13 / 2 := by
    norm_num [N6Cert.CII0.tp, N6Cert.CII0.tq]
  rw [htp] at hb
  rw [energy_eq' hu]
  unfold pot ip
  exact hb

/-- The statement of the certificate of cell II1. -/
theorem cellII1 : CellII (-24 / 25) (-9 / 10) := by
  intro x hu hlo hhi hiv
  have hK00 : N6Cert.CII1.claim.K 0 0 = ⟨0, 24, 25, 0, 9, 10⟩ := rfl
  have hK01 : N6Cert.CII1.claim.K 0 1 = ⟨0, 24, 25, 17, 0, 50⟩ := rfl
  have hK11 : N6Cert.CII1.claim.K 1 1 = ⟨0, 24, 25, 17, 0, 50⟩ := rfl
  have hC : CAP.Wsos.InClaim N6Cert.CII1.params.q N6Cert.CII1.cert N6Cert.CII1.claim.K cls2 x := by
    refine inClaim2 rfl rfl rfl hu ?_ ?_ ?_
    · rw [hK00, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK01, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK11, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
  have hb := N6Cert.CII1.bound hC
  rw [sum_pairs] at hb
  simp only [cls2_0, cls2_1, cls2_2, cls2_3, cls2_4, cls2_5, min_self, max_self, m01, M01,
    N6Cert.CII1.pot00, N6Cert.CII1.pot01, N6Cert.CII1.pot11] at hb
  have htp : ((N6Cert.CII1.tp : ℕ) : ℝ) / ((N6Cert.CII1.tq : ℕ) : ℝ) = 13 / 2 := by
    norm_num [N6Cert.CII1.tp, N6Cert.CII1.tq]
  rw [htp] at hb
  rw [energy_eq' hu]
  unfold pot ip
  exact hb

/-- The statement of the certificate of cell II2. -/
theorem cellII2 : CellII (-9 / 10) (-4 / 5) := by
  intro x hu hlo hhi hiv
  have hK00 : N6Cert.CII2.claim.K 0 0 = ⟨0, 9, 10, 0, 4, 5⟩ := rfl
  have hK01 : N6Cert.CII2.claim.K 0 1 = ⟨0, 9, 10, 17, 0, 50⟩ := rfl
  have hK11 : N6Cert.CII2.claim.K 1 1 = ⟨0, 9, 10, 17, 0, 50⟩ := rfl
  have hC : CAP.Wsos.InClaim N6Cert.CII2.params.q N6Cert.CII2.cert N6Cert.CII2.claim.K cls2 x := by
    refine inClaim2 rfl rfl rfl hu ?_ ?_ ?_
    · rw [hK00, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK01, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK11, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
  have hb := N6Cert.CII2.bound hC
  rw [sum_pairs] at hb
  simp only [cls2_0, cls2_1, cls2_2, cls2_3, cls2_4, cls2_5, min_self, max_self, m01, M01,
    N6Cert.CII2.pot00, N6Cert.CII2.pot01, N6Cert.CII2.pot11] at hb
  have htp : ((N6Cert.CII2.tp : ℕ) : ℝ) / ((N6Cert.CII2.tq : ℕ) : ℝ) = 13 / 2 := by
    norm_num [N6Cert.CII2.tp, N6Cert.CII2.tq]
  rw [htp] at hb
  rw [energy_eq' hu]
  unfold pot ip
  exact hb

/-- The statement of the certificate of cell II3. -/
theorem cellII3 : CellII (-4 / 5) (-7 / 10) := by
  intro x hu hlo hhi hiv
  have hK00 : N6Cert.CII3.claim.K 0 0 = ⟨0, 4, 5, 0, 7, 10⟩ := rfl
  have hK01 : N6Cert.CII3.claim.K 0 1 = ⟨0, 4, 5, 17, 0, 50⟩ := rfl
  have hK11 : N6Cert.CII3.claim.K 1 1 = ⟨0, 4, 5, 17, 0, 50⟩ := rfl
  have hC : CAP.Wsos.InClaim N6Cert.CII3.params.q N6Cert.CII3.cert N6Cert.CII3.claim.K cls2 x := by
    refine inClaim2 rfl rfl rfl hu ?_ ?_ ?_
    · rw [hK00, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK01, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      rw [hK11, ival_lo, ival_hi]
      norm_num
      obtain ⟨h1, h2⟩ := hiv i j hij
      exact ⟨by linarith, by linarith⟩
  have hb := N6Cert.CII3.bound hC
  rw [sum_pairs] at hb
  simp only [cls2_0, cls2_1, cls2_2, cls2_3, cls2_4, cls2_5, min_self, max_self, m01, M01,
    N6Cert.CII3.pot00, N6Cert.CII3.pot01, N6Cert.CII3.pot11] at hb
  have htp : ((N6Cert.CII3.tp : ℕ) : ℝ) / ((N6Cert.CII3.tq : ℕ) : ℝ) = 13 / 2 := by
    norm_num [N6Cert.CII3.tp, N6Cert.CII3.tq]
  rw [htp] at hb
  rw [energy_eq' hu]
  unfold pot ip
  exact hb

/-- The penalty of the pair of cell III in the certificate. -/
theorem penIII_pair {t : ℝ} (h : 0 ≤ t + 1) :
    1 / 21 * (t + 1) ≤ (15474250491067253436239052 + 15474250491067253436239052 * t) / 2 ^ 88 := by
  have e : (15474250491067253436239052 + 15474250491067253436239052 * t) / 2 ^ 88 = (15474250491067253436239052 / 2 ^ 88 : ℝ) * (t + 1) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) h

/-- The penalty of a point of the pair and another point of cell III in the certificate. -/
theorem penIII_cross (t : ℝ) : 1 / 21 * t ^ 2 ≤ (15474250491067253436239052 * t ^ 2) / 2 ^ 88 := by
  have e : (15474250491067253436239052 * t ^ 2) / 2 ^ 88 = (15474250491067253436239052 / 2 ^ 88 : ℝ) * t ^ 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg t)

/-- The penalty of two of the other points of cell III in the certificate. -/
theorem penIII_rest (t : ℝ) : 1 / 21 * (t + 1 / 3) ^ 2
    ≤ (1719361165674139270693228 + 10316166994044835624159368 * t + 15474250491067253436239052 * t ^ 2) / 2 ^ 88 := by
  have e : (1719361165674139270693228 + 10316166994044835624159368 * t + 15474250491067253436239052 * t ^ 2) / 2 ^ 88
      = (15474250491067253436239052 / 2 ^ 88 : ℝ) * (t + 1 / 3) ^ 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The statement of the certificate of cell III. -/
theorem cellIII : CellIII := by
  intro x hu hm hT
  have hK00 : N6Cert.CIII.claim.K 0 0 = ⟨0, 1, 1, 0, 99, 100⟩ := rfl
  have hK01 : N6Cert.CIII.claim.K 0 1 = ⟨0, 1, 1, 17, 0, 50⟩ := rfl
  have hK11 : N6Cert.CIII.claim.K 1 1 = ⟨0, 1, 1, 17, 0, 50⟩ := rfl
  have hC : CAP.Wsos.InClaim N6Cert.CIII.params.q N6Cert.CIII.cert N6Cert.CIII.claim.K cls2 x := by
    refine inClaim2 rfl rfl rfl hu ?_ ?_ ?_
    · rw [hK00, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith [ip_ge hu 0 1], by linarith⟩
    · intro i j hij
      rw [hK01, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith [ip_ge hu i j], by linarith [hT i j hij]⟩
    · intro i j hij
      rw [hK11, ival_lo, ival_hi]
      norm_num
      exact ⟨by linarith [ip_ge hu i j], by linarith [hT i j hij]⟩
  have hb := N6Cert.CIII.bound hC
  rw [sum_pairs] at hb
  simp only [cls2_0, cls2_1, cls2_2, cls2_3, cls2_4, cls2_5, min_self, max_self, m01, M01,
    N6Cert.CIII.pot00, N6Cert.CIII.pot01, N6Cert.CIII.pot11] at hb
  have htp : ((N6Cert.CIII.tp : ℕ) : ℝ) / ((N6Cert.CIII.tq : ℕ) : ℝ) = 1624981621 / 250000000 := by
    norm_num [N6Cert.CIII.tp, N6Cert.CIII.tq]
  rw [htp] at hb
  have h0 : 0 ≤ inner ℝ (x 0) (x 1) + 1 := by
    have := ip_ge hu 0 1
    unfold ip at this
    linarith
  rw [energy_eq' hu]
  unfold cA rA pot ip
  have p01 := penIII_pair h0
  have p02 := penIII_cross (inner ℝ (x 0) (x 2))
  have p03 := penIII_cross (inner ℝ (x 0) (x 3))
  have p04 := penIII_cross (inner ℝ (x 0) (x 4))
  have p05 := penIII_cross (inner ℝ (x 0) (x 5))
  have p12 := penIII_cross (inner ℝ (x 1) (x 2))
  have p13 := penIII_cross (inner ℝ (x 1) (x 3))
  have p14 := penIII_cross (inner ℝ (x 1) (x 4))
  have p15 := penIII_cross (inner ℝ (x 1) (x 5))
  have p23 := penIII_rest (inner ℝ (x 2) (x 3))
  have p24 := penIII_rest (inner ℝ (x 2) (x 4))
  have p25 := penIII_rest (inner ℝ (x 2) (x 5))
  have p34 := penIII_rest (inner ℝ (x 3) (x 4))
  have p35 := penIII_rest (inner ℝ (x 3) (x 5))
  have p45 := penIII_rest (inner ℝ (x 4) (x 5))
  linarith only [hb, p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]

/-- **The theorem for six points on the three-sphere.** The minimum of the harmonic energy of six points
on the unit sphere of `ℝ⁴` is `13 / 2`, and the minimizers are, up to linear isometries and relabelling,
exactly the antipodal pair with the orthogonal regular tetrahedron and the two equilateral triangles on
orthogonal great circles. -/
theorem harmonic6 : Harmonic6 :=
  harmonic6_of_cells N6Cert.G6.graph_ok cellI cellII0 cellII1 cellII2 cellII3 cellIII

/-- info: 'N6A.harmonic6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harmonic6

end N6A
