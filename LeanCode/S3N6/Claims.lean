module

public import S3N6.Basic
public import CAP.Wsos.Claims

/-!
# The claims of the cell certificates

A certificate of the library `CAP.Wsos` proves its bound for labelled configurations that satisfy a claim
(`CAP.Wsos.InClaim`): a class for every point, and an interval for the inner products of every pair type.
The six certificates of this proof use two class structures:

* one class for all six points (cell I), `inClaim1`;
* the class `0` for the points `0, 1` and the class `1` for the points `2, …, 5` (cells II and III),
  `cls2` and `inClaim2`.

Both certificates have one further class without points; it only serves the encoding of the certificate.
-/

@[expose] public section

namespace S3N6

open Finset CAP.Wsos

/-- The classes of the cells II and III: the points `0, 1` form the class `0`, the other points the class `1`. -/
def cls2 (i : Fin 6) : ℕ := if i.val < 2 then 0 else 1

theorem cls2_0 : cls2 0 = 0 := rfl
theorem cls2_1 : cls2 1 = 0 := rfl
theorem cls2_2 : cls2 2 = 1 := rfl
theorem cls2_3 : cls2 3 = 1 := rfl
theorem cls2_4 : cls2 4 = 1 := rfl
theorem cls2_5 : cls2 5 = 1 := rfl

/-- The end points of an interval of a claim. -/
theorem ival_lo (lp ln ld hp hn hd : ℕ) :
    (⟨lp, ln, ld, hp, hn, hd⟩ : Ival).lo = ((lp : ℝ) - (ln : ℝ)) / (ld : ℝ) := rfl

theorem ival_hi (lp ln ld hp hn hd : ℕ) :
    (⟨lp, ln, ld, hp, hn, hd⟩ : Ival).hi = ((hp : ℝ) - (hn : ℝ)) / (hd : ℝ) := rfl

/-- The claim of a certificate with one class of six points. -/
theorem inClaim1 {C : Cert} {K : ℕ → ℕ → Ival} {x : Fin 6 → E4} (h0 : C.n 0 = 6) (h1 : C.n 1 = 0)
    (hu : ∀ i, ‖x i‖ = 1)
    (h : ∀ i j : Fin 6, i ≠ j → (K 0 0).lo ≤ ip x i j ∧ ip x i j ≤ (K 0 0).hi) :
    InClaim 2 C K (fun _ : Fin 6 => 0) x where
  lab :=
    { lt := fun _ => by norm_num
      card := by
        intro a ha
        interval_cases a
        · rw [h0]
          simp
        · rw [h1]
          simp }
  unit := hu
  iv := fun i j hij _ => h i j hij

/-- The claim of a certificate with the classes `{0, 1}` and `{2, 3, 4, 5}`. -/
theorem inClaim2 {C : Cert} {K : ℕ → ℕ → Ival} {x : Fin 6 → E4} (h0 : C.n 0 = 2) (h1 : C.n 1 = 4)
    (h2 : C.n 2 = 0) (hu : ∀ i, ‖x i‖ = 1)
    (h00 : (K 0 0).lo ≤ ip x 0 1 ∧ ip x 0 1 ≤ (K 0 0).hi)
    (h01 : ∀ i j : Fin 6, i ≠ j → (K 0 1).lo ≤ ip x i j ∧ ip x i j ≤ (K 0 1).hi)
    (h11 : ∀ i j : Fin 6, i ≠ j → (K 1 1).lo ≤ ip x i j ∧ ip x i j ≤ (K 1 1).hi) :
    InClaim 3 C K cls2 x where
  lab :=
    { lt := fun i => by
        unfold cls2
        split_ifs <;> norm_num
      card := by
        intro a ha
        interval_cases a
        · rw [h0]
          decide
        · rw [h1]
          decide
        · rw [h2]
          decide }
  unit := hu
  iv := by
    intro i j hij hle
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · have ci : cls2 i = 0 := if_pos hi
        have cj : cls2 j = 0 := if_pos hj
        rw [ci, cj]
        have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
        have hc : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
        rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have ei : i = 0 := Fin.ext e1
          have ej : j = 1 := Fin.ext e2
          rw [ei, ej]
          exact h00
        · have ei : i = 1 := Fin.ext e1
          have ej : j = 0 := Fin.ext e2
          rw [ei, ej]
          have e := ip_comm x 1 0
          unfold ip at e h00
          rw [e]
          exact h00
      · have ci : cls2 i = 0 := if_pos hi
        have cj : cls2 j = 1 := if_neg hj
        rw [ci, cj]
        exact h01 i j hij
    · by_cases hj : j.val < 2
      · have ci : cls2 i = 1 := if_neg hi
        have cj : cls2 j = 0 := if_pos hj
        rw [ci, cj] at hle
        omega
      · have ci : cls2 i = 1 := if_neg hi
        have cj : cls2 j = 1 := if_neg hj
        rw [ci, cj]
        exact h11 i j hij

end S3N6
