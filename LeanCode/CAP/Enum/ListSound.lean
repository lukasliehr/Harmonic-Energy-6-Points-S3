module

public import CAP.Enum.Kernel

/-!
# E5, finite enumeration over a range and over a list: soundness

`allBelow_iff`: the loop accepts if and only if the test holds for every index below `n`.
`allList_iff`: the loop accepts if and only if the test holds for every entry of the list. This
module imports no module of Mathlib, so that a statement module that applies one theorem to many
instances does not pay for imports that it does not use.
-/

@[expose] public section

namespace CAP.Enum

theorem allBelow_iff (f : Nat → Bool) : ∀ n : Nat, allBelow f n = true ↔ ∀ k, k < n → f k = true
  | 0 => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | n + 1 => by
    have h : allBelow f (n + 1) = (f n && allBelow f n) := rfl
    rw [h, Bool.and_eq_true, allBelow_iff f n]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h2 k hlt
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

theorem allList_iff {α : Type} (f : α → Bool) :
    ∀ l : List α, allList f l = true ↔ ∀ x ∈ l, f x = true
  | [] => ⟨fun _ _ hx => (nomatch hx), fun _ => rfl⟩
  | y :: tl => by
    have h : allList f (y :: tl) = (f y && allList f tl) := rfl
    rw [h, Bool.and_eq_true, allList_iff f tl, List.forall_mem_cons]

end CAP.Enum
