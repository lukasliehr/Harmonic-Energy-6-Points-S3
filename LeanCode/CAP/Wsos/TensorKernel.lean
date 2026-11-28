module

public import CAP.Wsos.Kernel
public import CAP.Subdivision.PairKernel

/-!
# The inequality of a triple type by subdivision: the checker (`Init` only)

The checker `CAP.Wsos.checkTy` proves the inequality of a triple type, `Λ ≥ c` on its domain, by weighted sums
of squares. Here the same inequality is proved by subdivision in the Bernstein form, with the checker of
`CAP/Subdivision/PairKernel.lean`: `Λ - c ≥ 0` at all points of the cube `[-1, 1]³` at which a generator `g` of
the domain (the Gram determinant) is nonnegative.

**The layout of the tensor product.** For `P.k1 = n + 1`, `P.k2 = (n + 1)²` and `P.slots = (n + 1)³` the slot
of the monomial `x^a y^b z^c` in the number of a polynomial is the slot of the entry `(a, b, c)` of an array of
`CAP.Bernstein` with the slot width `V = P.W`. The number of the residual `Λ - c` modulo `2 ^ M`, with the
bias `2 ^ (aH - 1)` added to every slot (`resPp`), is therefore the array of the coefficients that the checker of
`CAP.Bernstein` reads; the bound of the coefficients (`bound`) is tested against the bias. The same holds for
the number of a generator (`genPp`).

* `hOk`: the flags of the triple type, the layout, the cube, the bound, and the tests of the root for the
  residual (`CAP.BernPair.stageOk` with `neg = 0`), whose narrow array is `x`.
* `gOk`: the same for the generator `g` (`neg = 1`: the array of `-g`).

The trees are checked by `CAP.BernPair.partOk` for the two arrays.
-/

@[expose] public section

namespace CAP.Wsos

open CAP

/-- The layout of the tensor product for the degree `n`: the slot of `x^a y^b z^c` is
`a + (n + 1) * b + (n + 1)² * c`, and the total degree is at most `n`. -/
def tensorOk (P : Params) (n : Nat) : Bool :=
  Nat.beq P.k1 (Nat.succ n) && Nat.beq P.k2 (Nat.mul (Nat.succ n) (Nat.succ n))
    && Nat.beq P.slots (Nat.mul (Nat.mul (Nat.succ n) (Nat.succ n)) (Nat.succ n)) && Nat.ble P.D n

/-- The arrays of the Bernstein checker have the slots of the layout, the bias fits into a slot, and the box is
the cube `[-1, 1]³`. -/
def cubeOk (P : Params) (Q : CAP.Bernstein.Params) : Bool :=
  Nat.beq Q.V P.W && Nat.ble 1 Q.aH && Nat.ble Q.aH P.W
    && Nat.beq Q.c1 0 && Nat.beq Q.w1 2 && Nat.beq Q.o1 1 && Nat.beq Q.q1 1
    && Nat.beq Q.c2 0 && Nat.beq Q.w2 2 && Nat.beq Q.o2 1 && Nat.beq Q.q2 1
    && Nat.beq Q.c3 0 && Nat.beq Q.w3 2 && Nat.beq Q.o3 1 && Nat.beq Q.q3 1

/-- The number `X` of a polynomial with the bias `2 ^ (aH - 1)` added to every slot, modulo `pM = 2 ^ M`. -/
def biased (P : Params) (aH pM X : Nat) : Nat :=
  Nat.land (Nat.add X (Nat.mul (Nat.shiftLeft 1 (Nat.sub aH 1)) (ones P.W P.slots))) (Nat.sub pM 1)

/-- The array of the coefficients of the residual `Λ - c - ∑ weights` of a triple type. -/
noncomputable def resPp (P : Params) (T : Ty) (aH : Nat) : Nat :=
  (fun pM => biased P aH pM (residual P T pM (Nat.sub pM 1))) (Nat.shiftLeft 1 (Nat.mul P.W P.slots))

/-- The array of the coefficients of the generator `g` in the coordinates of the box of a triple type. -/
noncomputable def genPp (P : Params) (T : Ty) (g : Gen) (aH : Nat) : Nat :=
  (fun pM => (fun mM => biased P aH pM
      (genGo P pM mM (aff pM mM T.bu (Nat.shiftLeft 1 P.W)) (aff pM mM T.bv (Nat.shiftLeft 1 (Nat.mul P.W P.k1)))
        (aff pM mM T.bt (Nat.shiftLeft 1 (Nat.mul P.W P.k2))) g.deg g.terms 0 0))
    (Nat.sub pM 1)) (Nat.shiftLeft 1 (Nat.mul P.W P.slots))

/-- The tests of the root for the residual of a triple type; `x` is its narrow array. -/
noncomputable def hOk (P : Params) (T : Ty) (Q : CAP.Bernstein.Params) (C At r Vt x : Nat) : Bool :=
  flags P T && tensorOk P Q.n && cubeOk P Q && Nat.blt (bound P T 0 0) (Nat.shiftLeft 1 (Nat.sub Q.aH 1))
    && frcN (resPp P T Q.aH) (fun Pp => CAP.BernPair.stageOk Q 0 Pp C At r Vt x)

/-- The tests of the root for the negative of the generator `g`; `x` is its narrow array. -/
noncomputable def gOk (P : Params) (T : Ty) (g : Gen) (Q : CAP.Bernstein.Params) (C At r Vt x : Nat) : Bool :=
  flags P T && tensorOk P Q.n && cubeOk P Q && termsOk g.deg g.terms && Nat.ble g.deg P.D
    && Nat.blt (nGen P g) (Nat.shiftLeft 1 (Nat.sub Q.aH 1))
    && frcN (genPp P T g Q.aH) (fun Pp => CAP.BernPair.stageOk Q 1 Pp C At r Vt x)

end CAP.Wsos
