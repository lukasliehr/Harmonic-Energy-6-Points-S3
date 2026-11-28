module

/-!
# Evaluation once (`Init` only)

The kernel evaluates a term where it is used, and a term that is used twice may be evaluated twice. `frcN v F` is
`F v` with the value of `v` as a numeral: the recursor of `Nat` needs the numeral of `v + 1` before it can take a
step. A checker passes every long number that it uses more than once through this function.
-/

@[expose] public section

namespace CAP

/-- `F v`, with the value of `v` as a numeral. -/
noncomputable def frcN {α : Type} (v : Nat) (F : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (F 0) (fun m _ => F m) (Nat.add v 1)

end CAP
