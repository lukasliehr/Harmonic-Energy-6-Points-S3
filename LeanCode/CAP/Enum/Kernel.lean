module

public import CAP.Interval.Kernel

/-!
# E5, finite enumeration: the checkers (`Init` only)

**Statement.** A property holds for every element of an explicit finite set.

`allBelow f n` is the loop that tests `f k` for all `k < n`. It is a structural recursion with
values in `Bool`; a quantifier over a range that is decided through `Decidable` instances is
slower in the kernel by two orders of magnitude.

`allList f l` is the loop that tests `f x` for all entries `x` of a list: many instances of an
element in one kernel evaluation. `allHigh w m x` tests with one mask that all `m` slots of a
packed number are nonnegative in the biased encoding: many instances merged into one.

`tableOk` is the loop over a table of enclosures: for every `k < n` the checker of
`CAP.Interval` accepts a program at the point with the midpoint `x0 + dx * k`, with the witnesses
of entry `k` and with the lower bound of entry `k` for the register `out`. The witnesses and the
lower bounds are packed numbers: entry `k` has `w` witnesses of width `ww`, and its lower bound
is slot `k` of `los`, of width `P.W`.
-/

@[expose] public section

namespace CAP.Enum

open CAP.Interval

/-- `f k = true` for all `k < n`. -/
noncomputable def allBelow (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => f k && ih) n

/-- `f x = true` for every entry `x` of the list. -/
noncomputable def allList {α : Type} (f : α → Bool) : List α → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => f x && ih)

/-- Every one of the `m` slots of width `w` of `x` is at least `2 ^ (w - 1)`, and `x` has no
further slots: one mask and two comparisons for all slots. -/
noncomputable def allHigh (w m x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.mul (Nat.shiftLeft 1 (Nat.sub w 1)) (ones w m)))
    (Nat.mul (Nat.shiftLeft 1 (Nat.sub w 1)) (ones w m)) &&
  Nat.beq (Nat.shiftRight x (Nat.mul w m)) 0

/-- The first `w` slots of width `ww` of `x`, as a list. -/
noncomputable def slotsList (ww : Nat) (w : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun _ ih x => List.cons (Nat.land x (mask ww)) (ih (Nat.shiftRight x ww))) w

/-- For every `k < n`: the point `x0 + dx * k` fits into a slot, and the program is accepted at
this point with the claim that register `out` is at least the lower bound of entry `k`. -/
noncomputable def tableOk (P : Params) (prog : List Instr) (out w ww x0 dx wits los : Nat) (n : Nat) : Bool :=
  allBelow (fun k =>
    Nat.blt (Nat.add x0 (Nat.mul dx k)) (Nat.shiftLeft 1 P.W) &&
    check P prog (slotsList ww w (Nat.shiftRight wits (Nat.mul (Nat.mul ww w) k)))
      (Nat.add x0 (Nat.mul dx k)) 1
      (List.cons (out, slot P.W los k, Nat.shiftLeft 1 (Nat.succ P.W)) List.nil)) n

end CAP.Enum
