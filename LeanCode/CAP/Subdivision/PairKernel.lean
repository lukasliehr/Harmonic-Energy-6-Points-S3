module

public import CAP.Subdivision.BernKernel
public import CAP.Core.Force

/-!
# The sign of a polynomial where a second polynomial is nonnegative, on a box: the checker (`Init` only)

**Statement.** Let `h` and `g` be polynomials in three variables with integer coefficients, of degree at
most `n` in each variable. Then `h ≥ 0` at every point of a box at which `g ≥ 0`.

**Arrays.** The arrays, their values at homogeneous coordinates `(u, v)` and the substitutions `half`,
`halfR` are those of `CAP.Bernstein` (`BernKernel.lean`). Two arrays are carried through a tree: `xh` for
`h` and `xg` for `-g`. Each has an offset, `Ah` respectively `Ag` times the binomial array `J`: the value of
the array minus the offset is a lower bound for a positive multiple of the polynomial at the point.

**The root** (`stageOk`). For each of the two polynomials the array of the root is computed by the checker
of `CAP.Bernstein` with a wide slot, from the exact coefficients: `B⁺ + (A * J - B⁻)` for `h`, and
`B⁻ + (A * J - B⁺)` for `-g`. A multiple `C * J` is subtracted, which lowers the offset to `A - C = At * 2 ^ r`.
Then every entry is divided by `2 ^ r`, rounded down, and written to a slot of the width of the tree
(`narrow`); the offset becomes `At`. The result is compared with the array that the certificate contains.

**The tree.** At a split both arrays are divided as in `CAP.Bernstein.child`. A leaf is

* `leaf M`: every entry of `2 ^ rho * xh + M * xg` is at least `2 ^ rho * Ah + M * Ag` times the entry of
  `J`. At a point with `g ≥ 0` the value of `xg` is at most its offset, hence the value of `xh` is at least
  its offset: `h ≥ 0`;
* `out`: every entry of `xg` is at least `Ag + 1` times the entry of `J`: `g < 0` on the box of the leaf.

**Division of a tree.** The arrays of the root are data, so the subtrees below a cut are checked by `treeOk`
in kernel evaluations of their own, each for the arrays that `CAP.Bernstein.child` gives along the way from
the root.

The checker is bit-exact with `bernpair.py`.
-/

@[expose] public section

namespace CAP.BernPair

open CAP CAP.Bernstein

/-- Parameters of the tree. -/
structure Params where
  /-- the polynomials have degree at most `n` in each variable -/
  n : Nat
  /-- slot width of the arrays of the tree -/
  V : Nat
  /-- the offset of the array of `h`, in units of `J` -/
  Ah : Nat
  /-- the offset of the array of `-g`, in units of `J` -/
  Ag : Nat
  /-- a multiplier `M` stands for `M / 2 ^ rho` -/
  rho : Nat

/-- A subdivision tree for a box in three coordinates. -/
inductive Tree where
  /-- the test with the multiplier `M` -/
  | leaf (M : Nat)
  /-- the second polynomial is negative on the box -/
  | out
  /-- the box is bisected in coordinate `a` (`0`, `1`; every other value means the third one) -/
  | split (a : Nat) (l r : Tree)

/-- The parameters of `CAP.Bernstein` with the degree and the slot width of the tree; `child` and `binomJ`
depend on these two only. -/
def bp (P : Params) : CAP.Bernstein.Params := ⟨P.n, P.V, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The entries of both sides of the test of a leaf with the multiplier `M` are below `2 ^ (V - 1)`. -/
def fits2 (P : Params) (M : Nat) : Bool :=
  Nat.blt
    (Nat.shiftLeft (Nat.succ (Nat.mul 2 (Nat.add (Nat.shiftLeft P.Ah P.rho) (Nat.mul M P.Ag)))) (Nat.mul 3 P.n))
    (Nat.shiftLeft 1 (Nat.sub P.V 1))

/-- A leaf with a multiplier; `J` is the binomial array. -/
def leafOk (P : Params) (J M xh xg : Nat) : Bool :=
  fits2 P M && CAP.UniPos.geTest P.V (cube P.n) (Nat.add (Nat.shiftLeft xh P.rho) (Nat.mul M xg))
    (Nat.mul (Nat.add (Nat.shiftLeft P.Ah P.rho) (Nat.mul M P.Ag)) J)

/-- A leaf on which the second polynomial is negative. -/
def outOk (P : Params) (J xg : Nat) : Bool :=
  CAP.UniPos.geTest P.V (cube P.n) xg (Nat.mul (Nat.succ P.Ag) J)

/-- The checker of a tree for the arrays `xh`, `xg`; `J` is the binomial array. -/
noncomputable def treeOk (P : Params) (J : Nat) : Tree → Nat → Nat → Bool :=
  Tree.rec (motive := fun _ => Nat → Nat → Bool)
    (fun M xh xg => leafOk P J M xh xg)
    (fun _ xg => outOk P J xg)
    (fun a _ _ ihl ihr xh xg =>
      frcN (child (bp P) a 0 xh) (fun yh => frcN (child (bp P) a 0 xg) (fun yg => ihl yh yg))
        && frcN (child (bp P) a 1 xh) (fun yh => frcN (child (bp P) a 1 xg) (fun yg => ihr yh yg)))

/-- The checker of a part of a tree: the binomial array and the two arrays are evaluated once. -/
noncomputable def partOk (P : Params) (T : Tree) (xh xg : Nat) : Bool :=
  frcN (binomJ (bp P)) (fun J => frcN xh (fun yh => frcN xg (fun yg => treeOk P J T yh yg)))

/-- The conditions on the parameters of the tree: the entries `2 * A * J` of both arrays are below
`2 ^ (V - 1)`. -/
def preOk (P : Params) : Bool :=
  Nat.ble 1 P.V && Nat.ble P.n P.V
    && Nat.blt (Nat.shiftLeft (Nat.succ (Nat.mul 2 P.Ah)) (Nat.mul 3 P.n)) (Nat.shiftLeft 1 (Nat.sub P.V 1))
    && Nat.blt (Nat.shiftLeft (Nat.succ (Nat.mul 2 P.Ag)) (Nat.mul 3 P.n)) (Nat.shiftLeft 1 (Nat.sub P.V 1))

/-! ## The arrays of the root -/

/-- The first `cnt` blocks of `s` slots of width `V` of `X`, each passed through `inner` and written to
blocks of `s` slots of width `Vt`. -/
noncomputable def narrowLvl (V Vt s : Nat) (inner : Nat → Nat) (X : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih
      (Nat.shiftLeft (inner (Nat.land (Nat.shiftRight X (Nat.mul (Nat.mul V s) k)) (mask (Nat.mul V s))))
        (Nat.mul (Nat.mul Vt s) k)))

/-- Every entry of an array with slots of width `V` is divided by `2 ^ r`, rounded down, reduced modulo
`2 ^ Vt` and written to a slot of width `Vt`. -/
noncomputable def narrow (V Vt r n X : Nat) : Nat :=
  narrowLvl V Vt (Nat.mul (Nat.succ n) (Nat.succ n))
    (fun X2 => narrowLvl V Vt (Nat.succ n)
      (fun X1 => narrowLvl V Vt 1 (fun X0 => Nat.land (Nat.shiftRight X0 r) (mask Vt)) X1 (Nat.succ n))
      X2 (Nat.succ n))
    X (Nat.succ n)

/-- The array of the root of `CAP.Bernstein` for the polynomial of the data (`neg = 0`), or for its
negative (every other value of `neg`). -/
noncomputable def wideX (Pw : CAP.Bernstein.Params) (neg Pp : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat)
    (Nat.add (rootP Pw Pp) (Nat.sub (Nat.mul Pw.A (binomJ Pw)) (rootN Pw Pp)))
    (fun _ _ => Nat.add (rootN Pw Pp) (Nat.sub (Nat.mul Pw.A (binomJ Pw)) (rootP Pw Pp))) neg

/-- The tests of the root for one of the two polynomials: the tests of `CAP.Bernstein`, the offset
`A = C + At * 2 ^ r`, the array minus `C * J` is at most `2 * At * 2 ^ r * J`, and its narrow form is `x`. -/
noncomputable def stageOk (Pw : CAP.Bernstein.Params) (neg Pp C At r Vt x : Nat) : Bool :=
  rootOk Pw Pp && Nat.beq Pw.A (Nat.add C (Nat.shiftLeft At r)) &&
  frcN (wideX Pw neg Pp) (fun X =>
    frcN (Nat.mul C (binomJ Pw)) (fun CJ =>
      CAP.UniPos.geTest Pw.V (cube Pw.n) X CJ &&
      frcN (Nat.sub X CJ) (fun X1 =>
        CAP.UniPos.geTest Pw.V (cube Pw.n) (Nat.mul (Nat.mul 2 (Nat.shiftLeft At r)) (binomJ Pw)) X1 &&
        Nat.beq (narrow Pw.V Vt r Pw.n X1) x)))

end CAP.BernPair
