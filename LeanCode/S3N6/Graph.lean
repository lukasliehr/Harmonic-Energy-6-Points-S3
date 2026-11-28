module

public import S3N6.LocalB
public import S3N6.GraphKernel
public import CAP.Enum.ListSound
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Sum

/-!
# The graph lemma

Let `x` be six points of the unit sphere of `ℝ⁴` with energy at most `13 / 2` such that the inner product of
every pair of distinct points lies within `1 / 40` of `0` or of `-1 / 2`. Call a pair an edge if its inner
product is below `-1 / 4`.

`nearB_of_graph`: after a relabelling of the points, the edges are the pairs of `0, 1, 2` and the pairs of
`3, 4, 5`; that is, the configuration satisfies the hypothesis `NearB` of the local theorem at B.

The proof (Section 3.6 of `AnalyticArguments`):

* There are exactly six edges (`pair_count`): the energy is at least `20 / 61` times the number of edges
  plus `20 / 41` times the number of the other pairs, which gives at least six edges; and the square of
  the norm of the sum of the points is nonnegative, which gives at most six.
* The checker `S3N6.Graph.graphOk` has verified for every graph with six edges that it consists of two
  triangles, or contains four pairwise adjacent vertices, or has a weighted diagonal dominance
  certificate (`graphOk_sound`, `certOk_cases`).
* Four pairwise adjacent points do not exist (`k4_contra`): the square of the norm of their sum would be
  at most `4 - 12 * 19 / 40 < 0`.
* A weighted diagonal dominance certificate is contradictory (`h_contra`): five points of `ℝ⁴` satisfy a
  nontrivial linear relation `∑ c k • x k = 0`; for the index `i` with the largest ratio `|c i| / z i` the
  inner product of the relation with `x i` gives `|c i| ≤ ∑ |c k| |⟪x i, x k⟫| < |c i|`.
* For two triangles a relabelling moves the sides to `0, 1, 2` and `3, 4, 5` (`exists_perm_side`).
-/

@[expose] public section

namespace S3N6

open Finset

namespace Graph

/-! ## The statements of the checker -/

theorem blt_spec {a b : ℕ} : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.blt_eq

theorem beq_spec {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- The checker accepts the certificate of every graph with six edges. -/
theorem graphOk_sound {table : ℕ} (h : graphOk table = true) {m : ℕ} (hm : m < 32768) (h6 : pc15 m = 6) :
    certOk m (entry table m) = true := by
  unfold graphOk at h
  have h1 := (CAP.Enum.allBelow_iff _ 128).mp h (m / 256) (by omega)
  have h2 := (CAP.Enum.allBelow_iff _ 256).mp h1 (m % 256) (Nat.mod_lt _ (by norm_num))
  have e : Nat.add (Nat.mul 256 (m / 256)) (m % 256) = m := Nat.div_add_mod m 256
  rw [e] at h2
  unfold stepOk at h2
  rw [h6] at h2
  simpa using h2

/-- The three kinds of certificates. -/
theorem certOk_cases {m c : ℕ} (h : certOk m c = true) :
    twoTri m = true ∨ (∃ a b c d, k4Ok m a b c d = true) ∨ (∃ Z w, hOk m Z w = true) := by
  unfold certOk at h
  cases h0 : Nat.beq (Nat.land c 7) 0
  · rw [h0, cond_false] at h
    cases h1 : Nat.beq (Nat.land c 7) 1
    · rw [h1, cond_false] at h
      exact Or.inr (Or.inr ⟨_, _, h⟩)
    · rw [h1, cond_true] at h
      exact Or.inr (Or.inl ⟨_, _, _, _, h⟩)
  · rw [h0, cond_true] at h
    exact Or.inl h

theorem adj_comm (m i j : ℕ) : adj m i j = adj m j i := by
  unfold adj
  rcases Nat.lt_trichotomy i j with h | h | h
  · have h1 : Nat.blt i j = true := blt_spec.mpr h
    have h2 : Nat.blt j i = false := Bool.eq_false_iff.mpr fun e => by
      have := blt_spec.mp e
      omega
    rw [h1, h2]
    rfl
  · subst h
    rfl
  · have h1 : Nat.blt j i = true := blt_spec.mpr h
    have h2 : Nat.blt i j = false := Bool.eq_false_iff.mpr fun e => by
      have := blt_spec.mp e
      omega
    rw [h1, h2]
    rfl

theorem pairOk_spec {m i j : ℕ} (h : pairOk m i j = true) :
    adj m i j = true ↔ side m i = side m j := by
  revert h
  unfold pairOk eqB
  cases adj m i j <;> cases side m i <;> cases side m j <;> simp

theorem k4Ok_spec {m a b c d : ℕ} (h : k4Ok m a b c d = true) :
    a < b ∧ b < c ∧ c < d ∧ d < 6 ∧ adj m a b = true ∧ adj m a c = true ∧ adj m a d = true
      ∧ adj m b c = true ∧ adj m b d = true ∧ adj m c d = true := by
  unfold k4Ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨blt_spec.mp h1, blt_spec.mp h2, blt_spec.mp h3, blt_spec.mp h4, h5, h6, h7, h8, h9, h10⟩

theorem rowOk_spec {m Z w i : ℕ} (h : rowOk m Z w i = true) (hi : i ≠ w) :
    term m Z w i 0 + term m Z w i 1 + term m Z w i 2 + term m Z w i 3 + term m Z w i 4 + term m Z w i 5
      < 40 * zv Z i := by
  unfold rowOk at h
  rcases Bool.or_eq_true _ _ ▸ h with h1 | h1
  · exact absurd (beq_spec.mp h1) hi
  · exact blt_spec.mp h1

theorem hOk_spec {m Z w : ℕ} (h : hOk m Z w = true) :
    w < 6 ∧ ∀ i, i < 6 → i ≠ w →
      term m Z w i 0 + term m Z w i 1 + term m Z w i 2 + term m Z w i 3 + term m Z w i 4 + term m Z w i 5
        < 40 * zv Z i := by
  unfold hOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, r0⟩, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩ := h
  refine ⟨blt_spec.mp hw, fun i hi hiw => ?_⟩
  interval_cases i
  · exact rowOk_spec r0 hiw
  · exact rowOk_spec r1 hiw
  · exact rowOk_spec r2 hiw
  · exact rowOk_spec r3 hiw
  · exact rowOk_spec r4 hiw
  · exact rowOk_spec r5 hiw

/-! ## The number of a graph with given edges -/

theorem bitN_eq (m k : ℕ) : bitN m k = m / 2 ^ k % 2 := by
  unfold bitN
  show (m >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- The number with fifteen given bits. -/
def mask15 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℕ) : ℕ :=
  c0 + 2 * (c1 + 2 * (c2 + 2 * (c3 + 2 * (c4 + 2 * (c5 + 2 * (c6 + 2 * (c7 + 2 * (c8 + 2 * (c9 + 2 * (c10 + 2 * (c11 + 2 * (c12 + 2 * (c13 + 2 * (c14))))))))))))))

theorem bitN_zero {c r : ℕ} (h : c ≤ 1) : bitN (c + 2 * r) 0 = c := by
  rw [bitN_eq, pow_zero, Nat.div_one]
  omega

theorem bitN_self {c : ℕ} (h : c ≤ 1) : bitN c 0 = c := by
  rw [bitN_eq, pow_zero, Nat.div_one]
  omega

theorem bitN_succ {c r : ℕ} (h : c ≤ 1) (k : ℕ) : bitN (c + 2 * r) (k + 1) = bitN r k := by
  rw [bitN_eq, bitN_eq, pow_succ]
  have e : (c + 2 * r) / (2 ^ k * 2) = r / 2 ^ k := by
    rw [mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    have e2 : (c + 2 * r) / 2 = r := by omega
    rw [e2]
  rw [e]

theorem mask15_bits {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℕ}
    (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1) (h4 : c4 ≤ 1) (h5 : c5 ≤ 1) (h6 : c6 ≤ 1) (h7 : c7 ≤ 1) (h8 : c8 ≤ 1) (h9 : c9 ≤ 1) (h10 : c10 ≤ 1) (h11 : c11 ≤ 1) (h12 : c12 ≤ 1) (h13 : c13 ≤ 1) (h14 : c14 ≤ 1) :
    mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 < 32768
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 0 = c0
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 1 = c1
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 2 = c2
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 3 = c3
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 4 = c4
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 5 = c5
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 6 = c6
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 7 = c7
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 8 = c8
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 9 = c9
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 10 = c10
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 11 = c11
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 12 = c12
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 13 = c13
      ∧ bitN (mask15 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) 14 = c14 := by
  unfold mask15
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bitN_zero h0
  · exact (bitN_succ h0 0).trans (bitN_zero h1)
  · exact (bitN_succ h0 1).trans ((bitN_succ h1 0).trans (bitN_zero h2))
  · exact (bitN_succ h0 2).trans ((bitN_succ h1 1).trans ((bitN_succ h2 0).trans (bitN_zero h3)))
  · exact (bitN_succ h0 3).trans ((bitN_succ h1 2).trans ((bitN_succ h2 1).trans ((bitN_succ h3 0).trans (bitN_zero h4))))
  · exact (bitN_succ h0 4).trans ((bitN_succ h1 3).trans ((bitN_succ h2 2).trans ((bitN_succ h3 1).trans ((bitN_succ h4 0).trans (bitN_zero h5)))))
  · exact (bitN_succ h0 5).trans ((bitN_succ h1 4).trans ((bitN_succ h2 3).trans ((bitN_succ h3 2).trans ((bitN_succ h4 1).trans ((bitN_succ h5 0).trans (bitN_zero h6))))))
  · exact (bitN_succ h0 6).trans ((bitN_succ h1 5).trans ((bitN_succ h2 4).trans ((bitN_succ h3 3).trans ((bitN_succ h4 2).trans ((bitN_succ h5 1).trans ((bitN_succ h6 0).trans (bitN_zero h7)))))))
  · exact (bitN_succ h0 7).trans ((bitN_succ h1 6).trans ((bitN_succ h2 5).trans ((bitN_succ h3 4).trans ((bitN_succ h4 3).trans ((bitN_succ h5 2).trans ((bitN_succ h6 1).trans ((bitN_succ h7 0).trans (bitN_zero h8))))))))
  · exact (bitN_succ h0 8).trans ((bitN_succ h1 7).trans ((bitN_succ h2 6).trans ((bitN_succ h3 5).trans ((bitN_succ h4 4).trans ((bitN_succ h5 3).trans ((bitN_succ h6 2).trans ((bitN_succ h7 1).trans ((bitN_succ h8 0).trans (bitN_zero h9)))))))))
  · exact (bitN_succ h0 9).trans ((bitN_succ h1 8).trans ((bitN_succ h2 7).trans ((bitN_succ h3 6).trans ((bitN_succ h4 5).trans ((bitN_succ h5 4).trans ((bitN_succ h6 3).trans ((bitN_succ h7 2).trans ((bitN_succ h8 1).trans ((bitN_succ h9 0).trans (bitN_zero h10))))))))))
  · exact (bitN_succ h0 10).trans ((bitN_succ h1 9).trans ((bitN_succ h2 8).trans ((bitN_succ h3 7).trans ((bitN_succ h4 6).trans ((bitN_succ h5 5).trans ((bitN_succ h6 4).trans ((bitN_succ h7 3).trans ((bitN_succ h8 2).trans ((bitN_succ h9 1).trans ((bitN_succ h10 0).trans (bitN_zero h11)))))))))))
  · exact (bitN_succ h0 11).trans ((bitN_succ h1 10).trans ((bitN_succ h2 9).trans ((bitN_succ h3 8).trans ((bitN_succ h4 7).trans ((bitN_succ h5 6).trans ((bitN_succ h6 5).trans ((bitN_succ h7 4).trans ((bitN_succ h8 3).trans ((bitN_succ h9 2).trans ((bitN_succ h10 1).trans ((bitN_succ h11 0).trans (bitN_zero h12))))))))))))
  · exact (bitN_succ h0 12).trans ((bitN_succ h1 11).trans ((bitN_succ h2 10).trans ((bitN_succ h3 9).trans ((bitN_succ h4 8).trans ((bitN_succ h5 7).trans ((bitN_succ h6 6).trans ((bitN_succ h7 5).trans ((bitN_succ h8 4).trans ((bitN_succ h9 3).trans ((bitN_succ h10 2).trans ((bitN_succ h11 1).trans ((bitN_succ h12 0).trans (bitN_zero h13)))))))))))))
  · exact (bitN_succ h0 13).trans ((bitN_succ h1 12).trans ((bitN_succ h2 11).trans ((bitN_succ h3 10).trans ((bitN_succ h4 9).trans ((bitN_succ h5 8).trans ((bitN_succ h6 7).trans ((bitN_succ h7 6).trans ((bitN_succ h8 5).trans ((bitN_succ h9 4).trans ((bitN_succ h10 3).trans ((bitN_succ h11 2).trans ((bitN_succ h12 1).trans ((bitN_succ h13 0).trans (bitN_self h14))))))))))))))

end Graph

open Graph

/-- The graph with the edges `e i j`, `i < j`, as a number. -/
def maskE (e : Fin 6 → Fin 6 → Bool) : ℕ :=
  mask15 (e 0 1).toNat (e 0 2).toNat (e 0 3).toNat (e 0 4).toNat (e 0 5).toNat (e 1 2).toNat (e 1 3).toNat (e 1 4).toNat (e 1 5).toNat (e 2 3).toNat (e 2 4).toNat (e 2 5).toNat (e 3 4).toNat (e 3 5).toNat (e 4 5).toNat

theorem maskE_spec (e : Fin 6 → Fin 6 → Bool) (hsym : ∀ i j, e i j = e j i) :
    maskE e < 32768 ∧ (∀ i j : Fin 6, i ≠ j → adj (maskE e) i.val j.val = e i j)
      ∧ pc15 (maskE e) = (e 0 1).toNat + (e 0 2).toNat + (e 0 3).toNat + (e 0 4).toNat + (e 0 5).toNat + (e 1 2).toNat + (e 1 3).toNat + (e 1 4).toNat + (e 1 5).toNat + (e 2 3).toNat + (e 2 4).toNat + (e 2 5).toNat + (e 3 4).toNat + (e 3 5).toNat + (e 4 5).toNat := by
  obtain ⟨hlt, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := mask15_bits
    (Bool.toNat_le (e 0 1)) (Bool.toNat_le (e 0 2)) (Bool.toNat_le (e 0 3)) (Bool.toNat_le (e 0 4)) (Bool.toNat_le (e 0 5)) (Bool.toNat_le (e 1 2)) (Bool.toNat_le (e 1 3)) (Bool.toNat_le (e 1 4)) (Bool.toNat_le (e 1 5)) (Bool.toNat_le (e 2 3)) (Bool.toNat_le (e 2 4)) (Bool.toNat_le (e 2 5)) (Bool.toNat_le (e 3 4)) (Bool.toNat_le (e 3 5)) (Bool.toNat_le (e 4 5))
  have hb : ∀ (k : ℕ) (b : Bool), bitN (maskE e) k = b.toNat → bit (maskE e) k = b := by
    intro k b h
    unfold bit
    rw [h]
    cases b <;> rfl
  refine ⟨hlt, ?_, ?_⟩
  · refine forall_pairs (P := fun i j => i ≠ j → adj (maskE e) i.val j.val = e i j) ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j h hji
      rw [adj_comm, hsym]
      exact h (Ne.symm hji)
    · intro i h
      exact absurd rfl h
    · intro _
      exact hb 0 _ b0
    · intro _
      exact hb 1 _ b1
    · intro _
      exact hb 2 _ b2
    · intro _
      exact hb 3 _ b3
    · intro _
      exact hb 4 _ b4
    · intro _
      exact hb 5 _ b5
    · intro _
      exact hb 6 _ b6
    · intro _
      exact hb 7 _ b7
    · intro _
      exact hb 8 _ b8
    · intro _
      exact hb 9 _ b9
    · intro _
      exact hb 10 _ b10
    · intro _
      exact hb 11 _ b11
    · intro _
      exact hb 12 _ b12
    · intro _
      exact hb 13 _ b13
    · intro _
      exact hb 14 _ b14
  · unfold pc15
    rw [show maskE e = mask15 (e 0 1).toNat (e 0 2).toNat (e 0 3).toNat (e 0 4).toNat (e 0 5).toNat (e 1 2).toNat (e 1 3).toNat (e 1 4).toNat (e 1 5).toNat (e 2 3).toNat (e 2 4).toNat (e 2 5).toNat (e 3 4).toNat (e 3 5).toNat (e 4 5).toNat from rfl,
      b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]

/-- The graph consists of two triangles: three vertices on each side, and two distinct vertices are adjacent
if and only if they lie on the same side. -/
theorem twoTri_spec {m : ℕ} (h : twoTri m = true) :
    (univ.filter fun i : Fin 6 => side m i.val = true).card = 3 ∧
      ∀ i j : Fin 6, i ≠ j → (adj m i.val j.val = true ↔ side m i.val = side m j.val) := by
  unfold twoTri at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩ := h
  constructor
  · have hs : ∀ i : ℕ, (if side m i = true then 1 else 0) = sideN m i := by
      intro i
      unfold sideN
      cases side m i <;> rfl
    rw [Finset.card_filter, Fin.sum_univ_six]
    show (if side m 0 = true then 1 else 0) + (if side m 1 = true then 1 else 0)
      + (if side m 2 = true then 1 else 0) + (if side m 3 = true then 1 else 0)
      + (if side m 4 = true then 1 else 0) + (if side m 5 = true then 1 else 0) = 3
    rw [hs, hs, hs, hs, hs, hs]
    exact beq_spec.mp h0
  · refine forall_pairs (P := fun i j => i ≠ j → (adj m i.val j.val = true ↔ side m i.val = side m j.val))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j h hji
      have h' := h (Ne.symm hji)
      rw [adj_comm m j.val i.val]
      exact ⟨fun a => (h'.mp a).symm, fun a => h'.mpr a.symm⟩
    · intro i h
      exact absurd rfl h
    · intro _
      exact pairOk_spec h01
    · intro _
      exact pairOk_spec h02
    · intro _
      exact pairOk_spec h03
    · intro _
      exact pairOk_spec h04
    · intro _
      exact pairOk_spec h05
    · intro _
      exact pairOk_spec h12
    · intro _
      exact pairOk_spec h13
    · intro _
      exact pairOk_spec h14
    · intro _
      exact pairOk_spec h15
    · intro _
      exact pairOk_spec h23
    · intro _
      exact pairOk_spec h24
    · intro _
      exact pairOk_spec h25
    · intro _
      exact pairOk_spec h34
    · intro _
      exact pairOk_spec h35
    · intro _
      exact pairOk_spec h45

/-- A relabelling that moves the side of three labels to the labels `0, 1, 2`. -/
theorem exists_perm_side (s : Fin 6 → Bool) (h : (univ.filter fun i => s i = true).card = 3) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i, s (σ i) = decide (i.val < 3) := by
  have h1 : Fintype.card {i : Fin 6 // i.val < 3} = Fintype.card {i : Fin 6 // s i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
    decide
  have h2 : Fintype.card {i : Fin 6 // ¬ i.val < 3} = Fintype.card {i : Fin 6 // ¬ s i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), fun i => ?_⟩
  by_cases hi : i.val < 3
  · have e : (Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2)) i
        = ((Fintype.equivOfCardEq h1) ⟨i, hi⟩ : Fin 6) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin 6 => i.val < 3) hi]
    rw [e, decide_eq_true hi]
    exact ((Fintype.equivOfCardEq h1) ⟨i, hi⟩).2
  · have e : (Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2)) i
        = ((Fintype.equivOfCardEq h2) ⟨i, hi⟩ : Fin 6) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin 6 => i.val < 3) hi]
    rw [e, decide_eq_false hi]
    exact Bool.eq_false_iff.mpr ((Fintype.equivOfCardEq h2) ⟨i, hi⟩).2

/-! ## The two contradictions -/

/-- Four points of the unit sphere with pairwise inner products at most `-19 / 40` do not exist. -/
theorem k4_contra {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) {a b c d : Fin 6} (hab : ip x a b ≤ -19 / 40)
    (hac : ip x a c ≤ -19 / 40) (had : ip x a d ≤ -19 / 40) (hbc : ip x b c ≤ -19 / 40)
    (hbd : ip x b d ≤ -19 / 40) (hcd : ip x c d ≤ -19 / 40) : False := by
  have h0 : 0 ≤ ‖x a + x b + x c + x d‖ ^ 2 := sq_nonneg _
  have e : ‖x a + x b + x c + x d‖ ^ 2
      = 4 + 2 * (ip x a b + ip x a c + ip x a d + ip x b c + ip x b d + ip x c d) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right]
    have ha := ip_self hu a
    have hb := ip_self hu b
    have hc := ip_self hu c
    have hd := ip_self hu d
    have s1 := ip_comm x b a
    have s2 := ip_comm x c a
    have s3 := ip_comm x d a
    have s4 := ip_comm x c b
    have s5 := ip_comm x d b
    have s6 := ip_comm x d c
    unfold ip at *
    linarith
  linarith

/-- **Weighted diagonal dominance is contradictory.** Let `β i j` be bounds for the absolute values of the
inner products, `w` a label and `z` nonnegative weights such that `∑ {j ≠ i, w} β i j z j < z i` for all
`i ≠ w`. Then the five points other than `x w` would be linearly independent. -/
theorem h_contra {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1) (β : Fin 6 → Fin 6 → ℝ)
    (hβ : ∀ i j, i ≠ j → |ip x i j| ≤ β i j) (w : Fin 6) (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hrow : ∀ i, i ≠ w → ∑ j, (if j = i ∨ j = w then 0 else β i j * z j) < z i) : False := by
  obtain ⟨c, hc, hcw, hsum⟩ := exists_dep6 x w
  have hzpos : ∀ i, i ≠ w → 0 < z i := fun i hi =>
    lt_of_le_of_lt (Finset.sum_nonneg fun j _ => by
      by_cases h : j = i ∨ j = w
      · rw [if_pos h]
      · rw [if_neg h]
        have hji : i ≠ j := fun e => h (Or.inl e.symm)
        exact mul_nonneg (le_trans (abs_nonneg _) (hβ i j hji)) (hz j)) (hrow i hi)
  obtain ⟨k0, hk0⟩ : ∃ k, c k ≠ 0 := by
    by_contra hcon
    exact hc (funext fun k => not_not.mp (not_exists.mp hcon k))
  have hk0w : k0 ≠ w := fun e => hk0 (e ▸ hcw)
  have hne : (univ.filter fun i : Fin 6 => i ≠ w).Nonempty := ⟨k0, by simp [hk0w]⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun i => |c i| / z i) hne
  have hiw : i ≠ w := (mem_filter.mp hi).2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |c i| / z i := ⟨_, rfl⟩
  have hck : ∀ k, k ≠ w → |c k| ≤ M * z k := fun k hk => by
    have h := hmax k (by simp [hk])
    rw [← hM] at h
    exact (div_le_iff₀ (hzpos k hk)).mp h
  have hMpos : 0 < M := by
    have h1 : 0 < |c k0| / z k0 := div_pos (abs_pos.mpr hk0) (hzpos k0 hk0w)
    have h2 := hmax k0 (by simp [hk0w])
    rw [← hM] at h2
    exact lt_of_lt_of_le h1 h2
  have hMi : M * z i = |c i| := by
    rw [hM]
    exact div_mul_cancel₀ _ (hzpos i hiw).ne'
  -- the inner product of the relation with `x i`
  have h0 : ∑ k, c k * ip x i k = 0 := by
    have h := congrArg (fun v => inner ℝ (x i) v) hsum
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
    exact h
  have hsplit : ∀ k, c k * ip x i k
      = (if k = i then c i else 0) + (if k = i ∨ k = w then 0 else c k * ip x i k) := by
    intro k
    by_cases h1 : k = i
    · subst h1
      simp [ip_self hu]
    · by_cases h2 : k = w
      · subst h2
        simp [h1, hcw]
      · simp [h1, h2]
  have h3 : c i + ∑ k, (if k = i ∨ k = w then 0 else c k * ip x i k) = 0 := by
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib] at h0
    simpa using h0
  have h4 : |c i| ≤ ∑ k, (if k = i ∨ k = w then 0 else M * (β i k * z k)) := by
    have e : c i = -∑ k, (if k = i ∨ k = w then 0 else c k * ip x i k) := by linarith
    rw [e, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases h : k = i ∨ k = w
    · rw [if_pos h, if_pos h, abs_zero]
    · rw [if_neg h, if_neg h, abs_mul]
      obtain ⟨hki, hkw⟩ := not_or.mp h
      have a1 := hck k hkw
      have a2 := hβ i k (Ne.symm hki)
      have a3 : 0 ≤ M * z k := le_trans (abs_nonneg _) a1
      calc |c k| * |ip x i k| ≤ (M * z k) * β i k := mul_le_mul a1 a2 (abs_nonneg _) a3
        _ = M * (β i k * z k) := by ring
  have h5 : ∑ k, (if k = i ∨ k = w then 0 else M * (β i k * z k))
      = M * ∑ k, (if k = i ∨ k = w then 0 else β i k * z k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k = i ∨ k = w
    · rw [if_pos h, if_pos h, mul_zero]
    · rw [if_neg h, if_neg h]
  have h6 : M * ∑ k, (if k = i ∨ k = w then 0 else β i k * z k) < M * z i :=
    mul_lt_mul_of_pos_left (hrow i hiw) hMpos
  linarith

/-! ## The edges of a configuration -/

/-- The pair `i, j` is an edge: its inner product is below `-1 / 4`. -/
noncomputable def edge (x : Fin 6 → E4) (i j : Fin 6) : Bool := decide (ip x i j < -1 / 4)

/-- The contribution of a pair to the energy and to the sum of the inner products. -/
theorem pair_count {x : Fin 6 → E4} {i j : Fin 6}
    (h : |ip x i j| ≤ 1 / 40 ∨ |ip x i j + 1 / 2| ≤ 1 / 40) :
    20 / 41 - 400 / 2501 * (((edge x i j).toNat : ℕ) : ℝ) ≤ pot (ip x i j)
      ∧ ip x i j ≤ 1 / 40 - 1 / 2 * (((edge x i j).toNat : ℕ) : ℝ) := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := abs_le.mp h
    have hd : edge x i j = false := decide_eq_false (by linarith)
    rw [hd]
    simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero]
    refine ⟨?_, h2⟩
    unfold pot
    rw [le_div_iff₀ (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := abs_le.mp h
    have hd : edge x i j = true := decide_eq_true (by linarith)
    rw [hd]
    simp only [Bool.toNat_true, Nat.cast_one, mul_one]
    refine ⟨?_, by linarith⟩
    unfold pot
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- **The graph lemma.** -/
theorem nearB_of_graph {table : ℕ} (hG : graphOk table = true) {x : Fin 6 → E4} (hu : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j : Fin 6, i ≠ j → |ip x i j| ≤ 1 / 40 ∨ |ip x i j + 1 / 2| ≤ 1 / 40)
    (hE : energy x ≤ 13 / 2) : ∃ σ : Equiv.Perm (Fin 6), NearB (ip (x ∘ σ)) := by
  have hsym : ∀ i j, edge x i j = edge x j i := fun i j => by
    unfold edge
    rw [ip_comm x i j]
  have he1 : ∀ i j, i ≠ j → edge x i j = true → |ip x i j + 1 / 2| ≤ 1 / 40 := by
    intro i j hij h
    have hlt : ip x i j < -1 / 4 := of_decide_eq_true h
    rcases hd i j hij with h1 | h1
    · have := (abs_le.mp h1).1
      linarith
    · exact h1
  have he0 : ∀ i j, i ≠ j → edge x i j = false → |ip x i j| ≤ 1 / 40 := by
    intro i j hij h
    have hge : ¬ ip x i j < -1 / 4 := of_decide_eq_false h
    rcases hd i j hij with h1 | h1
    · exact h1
    · have := (abs_le.mp h1).2
      exact absurd (by linarith) hge
  obtain ⟨hm, hadj, hpc⟩ := maskE_spec (edge x) hsym
  -- there are exactly six edges
  have h6 : pc15 (maskE (edge x)) = 6 := by
    rw [hpc]
    obtain ⟨u01, v01⟩ := pair_count (hd 0 1 (by decide))
    obtain ⟨u02, v02⟩ := pair_count (hd 0 2 (by decide))
    obtain ⟨u03, v03⟩ := pair_count (hd 0 3 (by decide))
    obtain ⟨u04, v04⟩ := pair_count (hd 0 4 (by decide))
    obtain ⟨u05, v05⟩ := pair_count (hd 0 5 (by decide))
    obtain ⟨u12, v12⟩ := pair_count (hd 1 2 (by decide))
    obtain ⟨u13, v13⟩ := pair_count (hd 1 3 (by decide))
    obtain ⟨u14, v14⟩ := pair_count (hd 1 4 (by decide))
    obtain ⟨u15, v15⟩ := pair_count (hd 1 5 (by decide))
    obtain ⟨u23, v23⟩ := pair_count (hd 2 3 (by decide))
    obtain ⟨u24, v24⟩ := pair_count (hd 2 4 (by decide))
    obtain ⟨u25, v25⟩ := pair_count (hd 2 5 (by decide))
    obtain ⟨u34, v34⟩ := pair_count (hd 3 4 (by decide))
    obtain ⟨u35, v35⟩ := pair_count (hd 3 5 (by decide))
    obtain ⟨u45, v45⟩ := pair_count (hd 4 5 (by decide))
    have hEn := energy_eq' hu
    have hQ := Q6_nonneg hu 1 1 1 1 1 1
    unfold Q6 at hQ
    have hK1 : (5 : ℝ) < ((((edge x 0 1).toNat + (edge x 0 2).toNat + (edge x 0 3).toNat + (edge x 0 4).toNat + (edge x 0 5).toNat + (edge x 1 2).toNat + (edge x 1 3).toNat + (edge x 1 4).toNat + (edge x 1 5).toNat + (edge x 2 3).toNat + (edge x 2 4).toNat + (edge x 2 5).toNat + (edge x 3 4).toNat + (edge x 3 5).toNat + (edge x 4 5).toNat : ℕ)) : ℝ) := by
      push_cast
      linarith only [hE, hEn, u01, u02, u03, u04, u05, u12, u13, u14, u15, u23, u24, u25, u34, u35, u45]
    have hK2 : ((((edge x 0 1).toNat + (edge x 0 2).toNat + (edge x 0 3).toNat + (edge x 0 4).toNat + (edge x 0 5).toNat + (edge x 1 2).toNat + (edge x 1 3).toNat + (edge x 1 4).toNat + (edge x 1 5).toNat + (edge x 2 3).toNat + (edge x 2 4).toNat + (edge x 2 5).toNat + (edge x 3 4).toNat + (edge x 3 5).toNat + (edge x 4 5).toNat : ℕ)) : ℝ) < 7 := by
      push_cast
      linarith only [hQ, v01, v02, v03, v04, v05, v12, v13, v14, v15, v23, v24, v25, v34, v35, v45]
    have hK3 : 5 < (edge x 0 1).toNat + (edge x 0 2).toNat + (edge x 0 3).toNat + (edge x 0 4).toNat + (edge x 0 5).toNat + (edge x 1 2).toNat + (edge x 1 3).toNat + (edge x 1 4).toNat + (edge x 1 5).toNat + (edge x 2 3).toNat + (edge x 2 4).toNat + (edge x 2 5).toNat + (edge x 3 4).toNat + (edge x 3 5).toNat + (edge x 4 5).toNat := by exact_mod_cast hK1
    have hK4 : (edge x 0 1).toNat + (edge x 0 2).toNat + (edge x 0 3).toNat + (edge x 0 4).toNat + (edge x 0 5).toNat + (edge x 1 2).toNat + (edge x 1 3).toNat + (edge x 1 4).toNat + (edge x 1 5).toNat + (edge x 2 3).toNat + (edge x 2 4).toNat + (edge x 2 5).toNat + (edge x 3 4).toNat + (edge x 3 5).toNat + (edge x 4 5).toNat < 7 := by exact_mod_cast hK2
    omega
  have hc := graphOk_sound hG hm h6
  rcases certOk_cases hc with hT | ⟨a, b, c, d, hK⟩ | ⟨Z, w, hH⟩
  · -- two triangles
    obtain ⟨hcard, hside⟩ := twoTri_spec hT
    obtain ⟨σ, hσ⟩ := exists_perm_side (fun i : Fin 6 => side (maskE (edge x)) i.val) hcard
    have hσ' : ∀ i, side (maskE (edge x)) (σ i).val = decide (i.val < 3) := hσ
    refine ⟨σ, ?_⟩
    have key : ∀ i j : Fin 6, i ≠ j →
        ((decide (i.val < 3) = decide (j.val < 3)) → |ip (x ∘ σ) i j + 1 / 2| ≤ 1 / 40) ∧
        ((decide (i.val < 3) ≠ decide (j.val < 3)) → |ip (x ∘ σ) i j| ≤ 1 / 40) := by
      intro i j hij
      have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      have ha := hadj (σ i) (σ j) hne
      have hs := hside (σ i) (σ j) hne
      rw [hσ' i, hσ' j] at hs
      constructor
      · intro h
        have h1 : adj (maskE (edge x)) (σ i).val (σ j).val = true := hs.mpr h
        rw [ha] at h1
        exact he1 (σ i) (σ j) hne h1
      · intro h
        have h1 : adj (maskE (edge x)) (σ i).val (σ j).val = false :=
          Bool.eq_false_iff.mpr fun h2 => h (hs.mp h2)
        rw [ha] at h1
        exact he0 (σ i) (σ j) hne h1
    exact ⟨(key 0 1 (by decide)).1 (by decide), (key 0 2 (by decide)).1 (by decide), (key 1 2 (by decide)).1 (by decide), (key 3 4 (by decide)).1 (by decide), (key 3 5 (by decide)).1 (by decide), (key 4 5 (by decide)).1 (by decide),
      (key 0 3 (by decide)).2 (by decide), (key 0 4 (by decide)).2 (by decide), (key 0 5 (by decide)).2 (by decide), (key 1 3 (by decide)).2 (by decide), (key 1 4 (by decide)).2 (by decide), (key 1 5 (by decide)).2 (by decide), (key 2 3 (by decide)).2 (by decide), (key 2 4 (by decide)).2 (by decide), (key 2 5 (by decide)).2 (by decide)⟩
  · -- four pairwise adjacent vertices
    exfalso
    obtain ⟨hab, hbc, hcd, hd6, h1, h2, h3, h4, h5, h6'⟩ := k4Ok_spec hK
    have t : ∀ i j : Fin 6, i ≠ j → adj (maskE (edge x)) i.val j.val = true → ip x i j ≤ -19 / 40 := by
      intro i j hij h
      rw [hadj i j hij] at h
      have := (abs_le.mp (he1 i j hij h)).2
      linarith
    exact k4_contra hu (a := ⟨a, by omega⟩) (b := ⟨b, by omega⟩) (c := ⟨c, by omega⟩) (d := ⟨d, by omega⟩)
      (t _ _ (Fin.ne_of_val_ne (by show a ≠ b; omega)) h1) (t _ _ (Fin.ne_of_val_ne (by show a ≠ c; omega)) h2)
      (t _ _ (Fin.ne_of_val_ne (by show a ≠ d; omega)) h3) (t _ _ (Fin.ne_of_val_ne (by show b ≠ c; omega)) h4)
      (t _ _ (Fin.ne_of_val_ne (by show b ≠ d; omega)) h5) (t _ _ (Fin.ne_of_val_ne (by show c ≠ d; omega)) h6')
  · -- weighted diagonal dominance
    exfalso
    obtain ⟨hw, hrows⟩ := hOk_spec hH
    refine h_contra hu (fun i j => if adj (maskE (edge x)) i.val j.val = true then 21 / 40 else 1 / 40) ?_
      ⟨w, hw⟩ (fun j => ((zv Z j.val : ℕ) : ℝ)) (fun j => Nat.cast_nonneg _) ?_
    · intro i j hij
      by_cases h : adj (maskE (edge x)) i.val j.val = true
      · rw [if_pos h]
        rw [hadj i j hij] at h
        obtain ⟨h1, h2⟩ := abs_le.mp (he1 i j hij h)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [if_neg h]
        have h' : adj (maskE (edge x)) i.val j.val = false := Bool.eq_false_iff.mpr h
        rw [hadj i j hij] at h'
        exact he0 i j hij h'
    · intro i hi
      have hr := hrows i.val i.isLt (fun e => hi (Fin.ext e))
      have hterm : ∀ j : Fin 6, ((term (maskE (edge x)) Z w i.val j.val : ℕ) : ℝ)
          = 40 * (if j = i ∨ j = ⟨w, hw⟩ then 0
            else (if adj (maskE (edge x)) i.val j.val = true then 21 / 40 else 1 / 40)
              * ((zv Z j.val : ℕ) : ℝ)) := by
        intro j
        unfold term
        by_cases h1 : j = i ∨ j = ⟨w, hw⟩
        · have hb : (Nat.beq j.val i.val || Nat.beq j.val w) = true := by
            rcases h1 with h1 | h1
            · rw [h1, Nat.beq_refl, Bool.true_or]
            · have hv : j.val = w := congrArg Fin.val h1
              rw [hv, Nat.beq_refl, Bool.or_true]
          rw [hb, if_pos h1, cond_true, Nat.cast_zero, mul_zero]
        · obtain ⟨h2, h3⟩ := not_or.mp h1
          have hb : (Nat.beq j.val i.val || Nat.beq j.val w) = false := by
            rw [Bool.or_eq_false_iff]
            exact ⟨Bool.eq_false_iff.mpr fun e => h2 (Fin.ext (beq_spec.mp e)),
              Bool.eq_false_iff.mpr fun e => h3 (Fin.ext (beq_spec.mp e))⟩
          rw [hb, if_neg h1, cond_false]
          cases h4 : adj (maskE (edge x)) i.val j.val
          · rw [cond_false, if_neg (by simp)]
            ring
          · rw [cond_true, if_pos rfl]
            show ((21 * zv Z j.val : ℕ) : ℝ) = _
            push_cast
            ring
      have h1 : (∑ j : Fin 6, term (maskE (edge x)) Z w i.val j.val) < 40 * zv Z i.val := by
        rw [Fin.sum_univ_six]
        exact hr
      have h2 : (((∑ j : Fin 6, term (maskE (edge x)) Z w i.val j.val : ℕ)) : ℝ)
          < ((40 * zv Z i.val : ℕ) : ℝ) := Nat.cast_lt.mpr h1
      rw [Nat.cast_sum, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum] at h2
      push_cast at h2
      linarith

/-- info: 'S3N6.nearB_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nearB_of_graph

end S3N6
