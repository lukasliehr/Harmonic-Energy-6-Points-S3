module

public import CAP.Wsos.Claims
public import CAP.Wsos.ExclKernel

/-!
# The typed three-point bound with rooted sums over the points other than the root

The data are those of a typed certificate with a phantom class `ph` (`ExclKernel.lean`). Let

* the Gram matrices of the rooted blocks have the form `Y Yᵀ`, and their rows of the phantom class vanish in
  the degree `0`,
* the inequality of every triple type hold (`TyHolds` for the record `tyOfX`),
* the list contain every triple type that occurs

(`CertHoldsX`). Let points of the unit sphere of `ℝ⁴` be labelled by classes with the sizes of the certificate
and lie in the domain of the checker (`InDomain`).

`typed_boundX`: then the sum of the constants of the triple types over the triples of points is at most
`3 ∑ i ≠ j, H (x i, x j)`, where `H` is the pair polynomial of the classes of the two points.

The proof verifies the hypotheses of `typed_sum` for the rooted forms `S i j k` that vanish if `j` or `k` is the
root `i`: their sum over `j, k` is the sum of the rooted forms over the points other than the root, which is
nonnegative (`rooted_root_nonneg` for these points), and the share equation contains the rooted forms at two
coinciding points only (`rootUse_zero`).

`bound_claimX`: with the checks of the domain (`domOk`), of a claim (`claimOk`), of the bound (`boundXOk`) and
functions `φ a b` with `H (a, b) ≤ 2 ^ sP * φ a b` on the intervals of the domain (`MinorantX`), every
configuration of the claim satisfies `tp / tq < ∑ i < j, φ (x i · x j)`. `minorantX_of_signs` gives `MinorantX`
for `φ a b t = 1 / (2 - 2 t) - Q a b (t) / 2 ^ sP` from the check `signsXOk`.
-/

@[expose] public section

namespace CAP.Wsos

open Finset CAP.ThreePoint

/-! ## The shares -/

/-- The share of the pair type `(a, b)` for one point of the class `c`. -/
noncomputable def sharePX (P : Params) (C : Cert) (ph a b c : ℕ) (w : ℝ) : ℝ :=
  shareV P ((2 : ℝ) ^ P.m) w (shareOfX C ph a b c) / ((shareOfX C ph a b c).mult : ℝ)

theorem shareOfX_last (C : Cert) (ph a b : ℕ) : shareOfX C ph a b (C.last a b)
    = ⟨mult C a b (C.last a b), C.H a b, tab (C.p a b) (C.last a b), tab (mult C a b) (C.last a b),
        [⟨C.gram a, ph, b⟩, ⟨C.gram b, ph, a⟩]⟩ := by
  unfold shareOfX
  rw [Nat.beq_refl]
  rfl

theorem shareOfX_ne (C : Cert) (ph : ℕ) {a b c : ℕ} (hc : c ≠ C.last a b) :
    shareOfX C ph a b c = ⟨1, C.p a b c, [], [], []⟩ := by
  have hb : Nat.beq c (C.last a b) = false := by
    cases hb : Nat.beq c (C.last a b) with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) hc
  unfold shareOfX
  rw [hb]
  rfl

theorem shareOfX_mult (C : Cert) (ph a b c : ℕ) : (shareOfX C ph a b c).mult = (shareOf C a b c).mult := by
  by_cases hc : c = C.last a b
  · rw [hc, shareOfX_last, shareOf_last]
  · rw [shareOfX_ne C ph hc, shareOf_ne C hc]

theorem sharePX_ne (P : Params) (C : Cert) (ph : ℕ) {a b c : ℕ} (hc : c ≠ C.last a b) (w : ℝ) :
    sharePX P C ph a b c w = 2 ^ P.aP * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.p a b c) := by
  unfold sharePX
  rw [shareOfX_ne C ph hc]
  simp [shareV]

theorem shareVX_last (P : Params) (C : Cert) (ph a b : ℕ) (w : ℝ) :
    shareV P ((2 : ℝ) ^ P.m) w (shareOfX C ph a b (C.last a b))
      = 2 ^ P.aP * (spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.H a b)
          - ∑ j ∈ range (C.last a b), (mult C a b j : ℝ) * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.p a b j))
        - 2 ^ P.aF * (rootUseV P ((2 : ℝ) ^ P.m) w ⟨C.gram a, ph, b⟩
          + rootUseV P ((2 : ℝ) ^ P.m) w ⟨C.gram b, ph, a⟩) := by
  have e : ∀ j ∈ range (C.last a b),
      (((tab (mult C a b) (C.last a b)).getD j 0 : ℕ) : ℝ)
          * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D ((tab (C.p a b) (C.last a b)).getD j 0)
        = (mult C a b j : ℝ) * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.p a b j) :=
    fun j hj => by rw [tab_getD _ (mem_range.mp hj), tab_getD _ (mem_range.mp hj)]
  rw [shareOfX_last]
  unfold shareV
  dsimp only
  rw [tab_length, sum_congr rfl e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- **The share equation over the classes.** -/
theorem share_class_sumX (P : Params) (C : Cert) (ph a b q : ℕ) (hl : C.last a b < q)
    (hpos : 0 < mult C a b (C.last a b)) (hz : ∀ x, C.last a b < x → x < q → mult C a b x = 0) (w : ℝ) :
    ∑ x ∈ range q, (mult C a b x : ℝ) * sharePX P C ph a b x w
      = pairH P C a b w - 2 ^ P.aF * (rootUseV P ((2 : ℝ) ^ P.m) w ⟨C.gram a, ph, b⟩
          + rootUseV P ((2 : ℝ) ^ P.m) w ⟨C.gram b, ph, a⟩) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = C.last a b + 1 + r := ⟨q - (C.last a b + 1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  have htail : ∑ x ∈ range r, (mult C a b (C.last a b + 1 + x) : ℝ) * sharePX P C ph a b (C.last a b + 1 + x) w = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [hz (C.last a b + 1 + x) (by omega) (by have := mem_range.mp hx; omega)]
    simp
  have hlow : ∀ x ∈ range (C.last a b), (mult C a b x : ℝ) * sharePX P C ph a b x w
      = (mult C a b x : ℝ) * (2 ^ P.aP * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.p a b x)) := by
    intro x hx
    rw [sharePX_ne P C ph (Nat.ne_of_lt (mem_range.mp hx))]
  have hmid : (mult C a b (C.last a b) : ℝ) * sharePX P C ph a b (C.last a b) w
      = shareV P ((2 : ℝ) ^ P.m) w (shareOfX C ph a b (C.last a b)) := by
    have hm : (shareOfX C ph a b (C.last a b)).mult = mult C a b (C.last a b) := by rw [shareOfX_last]
    have h0 : ((mult C a b (C.last a b) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    unfold sharePX
    rw [hm, mul_div_cancel₀ _ h0]
  have e2 : ∑ x ∈ range (C.last a b), (mult C a b x : ℝ) * (2 ^ P.aP * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.p a b x))
      = 2 ^ P.aP * ∑ j ∈ range (C.last a b), (mult C a b j : ℝ) * spolyV P.wP ((2 : ℝ) ^ P.m) w P.D (C.p a b j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [htail, sum_congr rfl hlow, hmid, shareVX_last, e2]
  unfold pairH
  ring

/-! ## The phantom class -/

theorem zeroBlock_sound {P : Params} {G ph b : ℕ} (h : zeroBlock P G ph b = true) (E w : ℝ) :
    linV P.wG E w P.d (P.q * (P.d + 1)) (blockOf P G P.d ph b) = 0 := by
  have h' : allN (fun j => allN (fun i =>
      Nat.beq (slot P.wG (blockOf P G P.d ph b) (P.q * (P.d + 1) * j + i)) (1 <<< (P.wG - 1))) (P.d + 1))
      (P.d + 1) = true := h
  rw [allN_iff] at h'
  unfold linV
  refine sum_eq_zero fun j hj => ?_
  have hj' := (allN_iff _ _).mp (h' j (mem_range.mp hj))
  have e : ∑ i ∈ range (P.d + 1), ((sdig P.wG (blockOf P G P.d ph b) (P.q * (P.d + 1) * j + i) : ℤ) : ℝ) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hs := Nat.eq_of_beq_eq_true (hj' i (mem_range.mp hi))
    rw [Nat.one_shiftLeft] at hs
    unfold sdig
    rw [hs]
    simp
  rw [e, zero_mul]

theorem phOk_sound {P : Params} {C : Cert} {ph : ℕ} (h : phOk P C ph = true) :
    ∀ a < P.q, ∀ b < P.q, ∀ E w : ℝ,
      linV P.wG E w P.d (P.q * (P.d + 1)) (blockOf P ((C.gram a).getD 0 0) P.d ph b) = 0 := by
  intro a ha b hb E w
  have h' := (all2N_iff _ _).mp h a ha b hb
  rw [← hd_eq]
  exact zeroBlock_sound h' E w

/-- With vanishing rows of the phantom class, the rooted blocks of the share equation are the rooted form at
two coinciding points. -/
theorem rootUse_zero (P : Params) (gram : List ℕ) (ph b : ℕ)
    (hz : ∀ E w : ℝ, linV P.wG E w P.d (P.q * (P.d + 1)) (blockOf P (gram.getD 0 0) P.d ph b) = 0)
    (hlen : gram.length ≤ P.d + 1) (E w : ℝ) :
    (P.d.factorial : ℝ) * rootUseV P E w ⟨gram, ph, b⟩ = rootedV P E w w E ⟨gram, b, b⟩ := by
  rw [rootedV_equal_points P ⟨gram, b, b⟩ hlen]
  unfold rootUseV
  dsimp only
  rw [hz]
  ring

/-! ## The hypotheses on the data -/

/-- The hypotheses on the data of a typed certificate with the phantom class `ph`. -/
structure CertHoldsX (P : Params) (C : Cert) (ph : ℕ) (xs : List TyX) : Prop where
  /-- the kernels are known to be positive up to the degree `8` -/
  deg : P.d ≤ 8
  gramLen : ∀ a < P.q, (C.gram a).length = P.d + 1
  /-- the Gram matrices of the rooted blocks have the form `Y Yᵀ` -/
  gram : ∀ a < P.q, ∃ cols : ℕ → List ℕ,
    ∀ k < (C.gram a).length, GramHolds P (P.d - k) (cols k) ((C.gram a).getD k 0)
  /-- the rows of the phantom class of the Gram matrices of degree `0` vanish -/
  zero : ∀ a < P.q, ∀ b < P.q, ∀ E w : ℝ,
    linV P.wG E w P.d (P.q * (P.d + 1)) (blockOf P ((C.gram a).getD 0 0) P.d ph b) = 0
  /-- the class of the share equation of a pair type is its largest class with further points -/
  last : ∀ a < P.q, ∀ b < P.q, a ≤ b →
    C.last a b < P.q ∧ 0 < mult C a b (C.last a b) ∧ ∀ x < P.q, C.last a b < x → mult C a b x = 0
  /-- the inequality of every triple type of the list -/
  ty : ∀ X ∈ xs, TyHolds P (tyOfX C ph X)
  /-- the list contains every triple type that occurs -/
  cover : ∀ a < P.q, ∀ b < P.q, ∀ c < P.q, a ≤ b → b ≤ c → 0 < mult C b c a → 0 < mult C a c b →
    0 < mult C a b c → hasX a b c xs = true

theorem tyAllX_nil (P : Params) (C : Cert) (ph : ℕ) : ∀ X ∈ ([] : List TyX), TyHolds P (tyOfX C ph X) :=
  fun _ h => by simp at h

theorem tyAllX_cons {P : Params} {C : Cert} {ph : ℕ} {X : TyX} {l : List TyX} (h : TyHolds P (tyOfX C ph X))
    (hl : ∀ Y ∈ l, TyHolds P (tyOfX C ph Y)) : ∀ Y ∈ X :: l, TyHolds P (tyOfX C ph Y) := by
  intro Y hY
  rcases List.mem_cons.mp hY with rfl | hY
  · exact h
  · exact hl Y hY

/-- **The inequality of a triple type at a point of its domain**, in the terms of the summation. -/
theorem ty_ineqX (P : Params) (C : Cert) (ph : ℕ) (X : TyX) (hT : TyHolds P (tyOfX C ph X))
    {u v t : ℝ} (h1 : 0 < (shareOf C X.a X.b X.c).mult) (h2 : 0 < (shareOf C X.a X.c X.b).mult)
    (h3 : 0 < (shareOf C X.b X.c X.a).mult) (hu : InBox (C.box X.a X.b) u)
    (hv : InBox (C.box X.a X.c) v) (ht : InBox (C.box X.b X.c) t)
    (hg : ∀ w ∈ X.weights, ∀ g ∈ w.gens, 0 ≤ genV ((2 : ℝ) ^ P.m) u v t g) :
    tyC P C X ≤ sharePX P C ph X.a X.b X.c u + sharePX P C ph X.a X.c X.b v + sharePX P C ph X.b X.c X.a t
      - 2 * (rootS P C X.a X.b X.c u v t + rootS P C X.b X.a X.c u t v + rootS P C X.c X.a X.b v t u) := by
  obtain ⟨x, hx, rfl⟩ := hu.exists_cube
  obtain ⟨y, hy, rfl⟩ := hv.exists_cube
  obtain ⟨z, hz, rfl⟩ := ht.exists_cube
  have h := hT x y z hx hy hz hg
  unfold lamV at h
  rw [fact_eq] at h
  push_cast at h
  rw [← shareOfX_mult C ph X.a X.b X.c] at h1
  rw [← shareOfX_mult C ph X.a X.c X.b] at h2
  rw [← shareOfX_mult C ph X.b X.c X.a] at h3
  unfold tyC sharePX rootS
  rw [← shareOfX_mult C ph X.a X.b X.c, ← shareOfX_mult C ph X.a X.c X.b, ← shareOfX_mult C ph X.b X.c X.a]
  exact div_ineq _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr h1)
    (Nat.cast_pos.mpr h2) (Nat.cast_pos.mpr h3) h

theorem rootS_symmX {P : Params} {C : Cert} {ph : ℕ} {xs : List TyX} (H : CertHoldsX P C ph xs) {a b c : ℕ}
    (ha : a < P.q) (hb : b < P.q) (hc : c < P.q) (w1 w2 w3 : ℝ) :
    rootS P C a c b w2 w1 w3 = rootS P C a b c w1 w2 w3 := by
  obtain ⟨cols, hG⟩ := H.gram a ha
  unfold rootS
  rw [rootedV_symm P (C.gram a) cols hG hb hc]

/-- The rooted blocks of the share equation of a pair with a root of the class `a` and a point of the class
`b`: the rooted form at two coinciding points. -/
theorem rootS_useX {P : Params} {C : Cert} {ph : ℕ} {xs : List TyX} (H : CertHoldsX P C ph xs) {a b : ℕ}
    (ha : a < P.q) (hb : b < P.q) (w : ℝ) :
    2 ^ P.aF * rootUseV P ((2 : ℝ) ^ P.m) w ⟨C.gram a, ph, b⟩ = rootS P C a b b w w ((2 : ℝ) ^ P.m) := by
  have hlen := H.gramLen a ha
  have hne : ((P.d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  unfold rootS
  rw [← rootUse_zero P (C.gram a) ph b (H.zero a ha b hb) (by omega)]
  field_simp

/-! ## Sums over the points other than one point -/

theorem sum_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g : ι → ℝ) :
    ∑ j : {j : ι // j ≠ i}, g j.1 = ∑ j, if j ≠ i then g j else 0 := by
  rw [← sum_filter, ← sum_subtype (univ.filter fun j => j ≠ i) (fun j => by simp) g]

section Points

variable {P : Params} {C : Cert} {ph : ℕ} {xs : List TyX} {ι : Type*} [Fintype ι] [DecidableEq ι] {cls : ι → ℕ}
  {x : ι → EuclideanSpace ℝ (Fin 4)}

/-- The rooted forms of the root `x i` over the points other than the root are positive. -/
theorem rootS_sum_nonnegX (H : CertHoldsX P C ph xs) (hD : InDomain P C xs cls x) (i : ι) :
    0 ≤ ∑ j, ∑ k, if j ≠ i ∧ k ≠ i then
      rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k) else 0 := by
  obtain ⟨cols, hG⟩ := H.gram (cls i) (hD.lab.lt i)
  have hlen := H.gramLen (cls i) (hD.lab.lt i)
  have h := rooted_root_nonneg P (C.gram (cls i)) cols (by have := H.deg; omega) hG
    (fun j : {j : ι // j ≠ i} => cls j.1) (fun j => hD.lab.lt j.1) (fun j : {j : ι // j ≠ i} => x j.1)
    (fun j => hD.unit j.1) (x i) (hD.unit i) ((2 : ℝ) ^ P.m)
  have e : (∑ j, ∑ k, if j ≠ i ∧ k ≠ i then
        rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k) else 0)
      = 2 ^ P.aF * (∑ j : {j : ι // j ≠ i}, ∑ k : {k : ι // k ≠ i},
          rootedV P ((2 : ℝ) ^ P.m) ((2 : ℝ) ^ P.m * inner ℝ (x i) (x j.1))
            ((2 : ℝ) ^ P.m * inner ℝ (x i) (x k.1)) ((2 : ℝ) ^ P.m * inner ℝ (x j.1) (x k.1))
            ⟨C.gram (cls i), cls j.1, cls k.1⟩) / (P.d.factorial : ℝ) := by
    rw [sum_subtype_ne i (fun j => ∑ k : {k : ι // k ≠ i},
      rootedV P ((2 : ℝ) ^ P.m) ((2 : ℝ) ^ P.m * inner ℝ (x i) (x j))
        ((2 : ℝ) ^ P.m * inner ℝ (x i) (x k.1)) ((2 : ℝ) ^ P.m * inner ℝ (x j) (x k.1))
        ⟨C.gram (cls i), cls j, cls k.1⟩), mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ≠ i
    · rw [if_pos hj, sum_subtype_ne i (fun k =>
        rootedV P ((2 : ℝ) ^ P.m) ((2 : ℝ) ^ P.m * inner ℝ (x i) (x j))
          ((2 : ℝ) ^ P.m * inner ℝ (x i) (x k)) ((2 : ℝ) ^ P.m * inner ℝ (x j) (x k))
          ⟨C.gram (cls i), cls j, cls k⟩), mul_sum, sum_div]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≠ i
      · rw [if_pos hk, if_pos ⟨hj, hk⟩]
        rfl
      · rw [if_neg hk, if_neg (fun h => hk h.2)]
        simp
    · rw [if_neg hj]
      simp only [mul_zero, zero_div]
      exact sum_eq_zero fun k _ => if_neg (fun h => hj h.1)
  rw [e]
  exact div_nonneg (mul_nonneg (by positivity) h) (Nat.cast_nonneg _)

/-- The share equation at a pair of points whose classes are in order. -/
theorem share_pointsX (H : CertHoldsX P C ph xs) (hD : InDomain P C xs cls x) {i j : ι} (hij : i ≠ j)
    (hle : cls i ≤ cls j) :
    (∑ k, if i ≠ k ∧ j ≠ k then sharePX P C ph (cls i) (cls j) (cls k) (wv P.m x i j) else 0)
      = pairH P C (cls i) (cls j) (wv P.m x i j)
        - (rootS P C (cls i) (cls j) (cls j) (wv P.m x i j) (wv P.m x i j) ((2 : ℝ) ^ P.m)
          + rootS P C (cls j) (cls i) (cls i) (wv P.m x i j) (wv P.m x i j) ((2 : ℝ) ^ P.m)) := by
  have hi := hD.lab.lt i
  have hj := hD.lab.lt j
  obtain ⟨hl, hpos, hz⟩ := H.last _ hi _ hj hle
  rw [hD.lab.sum_others hij (fun c => sharePX P C ph (cls i) (cls j) c (wv P.m x i j)),
    share_class_sumX P C ph _ _ _ hl hpos (fun y h1 h2 => hz y h2 h1), mul_add, rootS_useX H hi hj,
    rootS_useX H hj hi]

/-- The inequality of the triple type at a triple of points whose classes are in order. -/
theorem lam_pointsX (H : CertHoldsX P C ph xs) (hD : InDomain P C xs cls x) {i j k : ι} (hd : Distinct3 i j k)
    (hij : cls i ≤ cls j) (hjk : cls j ≤ cls k) :
    tyC P C (findX (cls i) (cls j) (cls k) xs)
      ≤ sharePX P C ph (cls i) (cls j) (cls k) (wv P.m x i j) + sharePX P C ph (cls i) (cls k) (cls j) (wv P.m x i k)
        + sharePX P C ph (cls j) (cls k) (cls i) (wv P.m x j k)
        - 2 * (rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k)
          + rootS P C (cls j) (cls i) (cls k) (wv P.m x i j) (wv P.m x j k) (wv P.m x i k)
          + rootS P C (cls k) (cls i) (cls j) (wv P.m x i k) (wv P.m x j k) (wv P.m x i j)) := by
  have L := hD.lab
  have m1 : 0 < mult C (cls i) (cls j) (cls k) := L.mult_pos hd
  have m2 : 0 < mult C (cls i) (cls k) (cls j) := L.mult_pos ⟨hd.2.1, hd.1, hd.2.2.symm⟩
  have m3 : 0 < mult C (cls j) (cls k) (cls i) := L.mult_pos ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
  obtain ⟨hmem, ha, hb, hc⟩ :=
    findX_spec _ _ _ xs (H.cover _ (L.lt i) _ (L.lt j) _ (L.lt k) hij hjk m3 m2 m1)
  have key := ty_ineqX P C ph (findX (cls i) (cls j) (cls k) xs) (H.ty _ hmem) (u := wv P.m x i j)
    (v := wv P.m x i k) (t := wv P.m x j k)
  rw [ha, hb, hc] at key
  exact key (shareOf_mult_pos C m1) (shareOf_mult_pos C m2) (shareOf_mult_pos C m3)
    (hD.box i j hd.1 hij) (hD.box i k hd.2.1 (le_trans hij hjk)) (hD.box j k hd.2.2 hjk) (hD.gens i j k hd hij hjk)

/-- **The typed three-point bound with rooted sums over the points other than the root.** For points of the
unit sphere of `ℝ⁴` in the domain of a typed certificate, the sum of the constants of the triple types over the
triples of distinct points is at most three times the sum of the pair polynomials over the pairs of distinct
points. -/
theorem typed_boundX (H : CertHoldsX P C ph xs) (hD : InDomain P C xs cls x) :
    dsum3 (fun i j k => tyC P C (findX (lo3 (cls i) (cls j) (cls k)) (mid3 (cls i) (cls j) (cls k))
        (hi3 (cls i) (cls j) (cls k)) xs))
      ≤ 3 * (∑ i, ∑ j, if i ≠ j then
          pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv P.m x i j) else 0) := by
  have L := hD.lab
  have hw : ∀ i, wv P.m x i i = (2 : ℝ) ^ P.m := fun i => wv_self P.m x (hD.unit i)
  set S : ι → ι → ι → ℝ := fun i j k => if j ≠ i ∧ k ≠ i then
    rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k) else 0 with hS
  -- the share equation
  have hshare : ∀ i j, i ≠ j →
      (∑ k, if i ≠ k ∧ j ≠ k then
          sharePX P C ph (min (cls i) (cls j)) (max (cls i) (cls j)) (cls k) (wv P.m x i j) else 0)
        = pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv P.m x i j)
          - (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i) := by
    intro i j hij
    have hji : j ≠ i := Ne.symm hij
    have s1 : S i i j = 0 := if_neg (fun h => h.1 rfl)
    have s2 : S i j i = 0 := if_neg (fun h => h.2 rfl)
    have s3 : S i j j = rootS P C (cls i) (cls j) (cls j) (wv P.m x i j) (wv P.m x i j) ((2 : ℝ) ^ P.m) := by
      rw [hS]
      simp only
      rw [if_pos ⟨hji, hji⟩, hw j]
    have s4 : S j j i = 0 := if_neg (fun h => h.1 rfl)
    have s5 : S j i j = 0 := if_neg (fun h => h.2 rfl)
    have s6 : S j i i = rootS P C (cls j) (cls i) (cls i) (wv P.m x j i) (wv P.m x j i) ((2 : ℝ) ^ P.m) := by
      rw [hS]
      simp only
      rw [if_pos ⟨hij, hij⟩, hw i]
    rw [s1, s2, s3, s4, s5, s6]
    rcases le_total (cls i) (cls j) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, share_pointsX H hD hij hle, wv_comm P.m x j i]
      ring
    · have e := share_pointsX H hD hji hle
      have e' : (∑ k, if i ≠ k ∧ j ≠ k then sharePX P C ph (cls j) (cls i) (cls k) (wv P.m x i j) else 0)
          = ∑ k, if j ≠ k ∧ i ≠ k then sharePX P C ph (cls j) (cls i) (cls k) (wv P.m x i j) else 0 :=
        sum_congr rfl fun k _ => if_congr and_comm rfl rfl
      rw [wv_comm P.m x i j] at e
      rw [min_eq_right hle, max_eq_left hle, wv_comm P.m x i j, e', e]
      ring
  -- the inequality of the triple types
  have hlam0 : ∀ i j k, Distinct3 i j k →
      tyC P C (findX (lo3 (cls i) (cls j) (cls k)) (mid3 (cls i) (cls j) (cls k)) (hi3 (cls i) (cls j) (cls k)) xs)
        ≤ sharePX P C ph (min (cls i) (cls j)) (max (cls i) (cls j)) (cls k) (wv P.m x i j)
          + sharePX P C ph (min (cls i) (cls k)) (max (cls i) (cls k)) (cls j) (wv P.m x i k)
          + sharePX P C ph (min (cls j) (cls k)) (max (cls j) (cls k)) (cls i) (wv P.m x j k)
          - 2 * (rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k)
            + rootS P C (cls j) (cls i) (cls k) (wv P.m x j i) (wv P.m x j k) (wv P.m x i k)
            + rootS P C (cls k) (cls i) (cls j) (wv P.m x k i) (wv P.m x k j) (wv P.m x i j)) := by
    refine of_sorted cls _ ?_ ?_ ?_
    · intro i j k hq hd
      have h0 := hq ((distinct3_swap12 i j k).mp hd)
      obtain ⟨a1, a2, a3⟩ := sort3_swap12 (cls i) (cls j) (cls k)
      have e2 : rootS P C (cls k) (cls j) (cls i) (wv P.m x k j) (wv P.m x k i) (wv P.m x j i)
          = rootS P C (cls k) (cls i) (cls j) (wv P.m x k i) (wv P.m x k j) (wv P.m x i j) := by
        rw [wv_comm P.m x i j]
        exact rootS_symmX H (L.lt k) (L.lt i) (L.lt j) _ _ _
      rw [a1, a2, a3, min_comm (cls j) (cls i), max_comm (cls j) (cls i), e2]
      rw [wv_comm P.m x i j] at h0 ⊢
      linarith
    · intro i j k hq hd
      have h0 := hq ((distinct3_swap23 i j k).mp hd)
      obtain ⟨a1, a2, a3⟩ := sort3_swap23 (cls i) (cls j) (cls k)
      have e2 : rootS P C (cls i) (cls k) (cls j) (wv P.m x i k) (wv P.m x i j) (wv P.m x k j)
          = rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k) := by
        rw [wv_comm P.m x j k]
        exact rootS_symmX H (L.lt i) (L.lt j) (L.lt k) _ _ _
      rw [a1, a2, a3, min_comm (cls k) (cls j), max_comm (cls k) (cls j), e2]
      rw [wv_comm P.m x j k] at h0 ⊢
      linarith
    · intro i j k hij hjk hd
      have h0 := lam_pointsX H hD hd hij hjk
      obtain ⟨a1, a2, a3⟩ := sort3_sorted hij hjk
      rw [a1, a2, a3, min_eq_left hij, max_eq_right hij, min_eq_left (le_trans hij hjk),
        max_eq_right (le_trans hij hjk), min_eq_left hjk, max_eq_right hjk, wv_comm P.m x i j, wv_comm P.m x i k,
        wv_comm P.m x j k]
      exact h0
  have hlam : ∀ i j k, Distinct3 i j k →
      tyC P C (findX (lo3 (cls i) (cls j) (cls k)) (mid3 (cls i) (cls j) (cls k)) (hi3 (cls i) (cls j) (cls k)) xs)
        ≤ sharePX P C ph (min (cls i) (cls j)) (max (cls i) (cls j)) (cls k) (wv P.m x i j)
          + sharePX P C ph (min (cls i) (cls k)) (max (cls i) (cls k)) (cls j) (wv P.m x i k)
          + sharePX P C ph (min (cls j) (cls k)) (max (cls j) (cls k)) (cls i) (wv P.m x j k)
          - 2 * (S i j k + S j i k + S k i j) := by
    intro i j k hd
    have s1 : S i j k = rootS P C (cls i) (cls j) (cls k) (wv P.m x i j) (wv P.m x i k) (wv P.m x j k) :=
      if_pos ⟨hd.1.symm, hd.2.1.symm⟩
    have s2 : S j i k = rootS P C (cls j) (cls i) (cls k) (wv P.m x j i) (wv P.m x j k) (wv P.m x i k) :=
      if_pos ⟨hd.1, hd.2.2.symm⟩
    have s3 : S k i j = rootS P C (cls k) (cls i) (cls j) (wv P.m x k i) (wv P.m x k j) (wv P.m x i j) :=
      if_pos ⟨hd.2.1, hd.2.2⟩
    rw [s1, s2, s3]
    exact hlam0 i j k hd
  have h := typed_sum S
    (fun i j k => sharePX P C ph (min (cls i) (cls j)) (max (cls i) (cls j)) (cls k) (wv P.m x i j))
    (fun i j k => tyC P C (findX (lo3 (cls i) (cls j) (cls k)) (mid3 (cls i) (cls j) (cls k))
      (hi3 (cls i) (cls j) (cls k)) xs))
    (fun i j => pairH P C (min (cls i) (cls j)) (max (cls i) (cls j)) (wv P.m x i j))
    (rootS_sum_nonnegX H hD) hshare hlam
  have hzero : ∑ i, S i i i = 0 := sum_eq_zero fun i _ => if_neg (fun h => h.1 rfl)
  rw [hzero, mul_zero, add_zero] at h
  exact h

end Points

end CAP.Wsos
