module

public import CAP.Enum.Kernel

/-!
# The graph lemma: the checker (`Init` only)

A graph on the vertices `0, …, 5` is a number `m < 2 ^ 15`: bit `pidx i j` of `m` says whether the pair
`i < j` is an edge, where `pidx i j` is the index of the pair in the lexicographic order.

In the proof the edges are the pairs of points whose inner product is close to `-1 / 2`; the inner products
of all other pairs are close to `0`, and there are exactly six edges. The checker `graphOk` runs through
all graphs with six edges and verifies for each of them one of three properties, with a certificate
from a table (`certOk`):

* `twoTri`: the graph consists of two disjoint triangles. With `side i = (i = 0 or i is adjacent to 0)`,
  three vertices lie on each side, and two distinct vertices are adjacent if and only if they lie on the
  same side.
* `k4Ok`: four vertices `a < b < c < d` are pairwise adjacent. (Then the square of the norm of the sum of
  the four points would be negative.)
* `hOk`: a vertex `w` and weights `z i` such that for every vertex `i ≠ w`

    `21 ∑ {j ~ i, j ≠ w} z j + ∑ {j ≁ i, j ≠ i, j ≠ w} z j < 40 z i`.

  (Then the Gram matrix of the five points other than `w` is strictly diagonally dominant with the weights
  `z`, so the five points are linearly independent, which is impossible in `ℝ⁴`.)

The certificate of a graph is a number `c`: `c mod 8 = 0` for two triangles; `c = 1 + 8 (a + 8 b + 64 c +
512 d)` for four pairwise adjacent vertices; `c = 2 + 8 (w + 8 Z)` with `Z = ∑ z i 256 ^ i` for the third
property. The table is one number with a slot of 56 bits for every graph.

The soundness theorems are in `S3N6/Graph.lean`; the table is computed by `Certificates/Source/convert/graphcert.py`.
-/

@[expose] public section

namespace S3N6.Graph

/-- Bit `k` of `m`, as a number. -/
noncomputable def bitN (m k : Nat) : Nat := Nat.land (Nat.shiftRight m k) 1

/-- Bit `k` of `m`. -/
noncomputable def bit (m k : Nat) : Bool := Nat.beq (bitN m k) 1

/-- The index of the pair `i < j` in the lexicographic order of the pairs of `0, …, 5`. -/
noncomputable def pidx (i j : Nat) : Nat :=
  Nat.add (Nat.div (Nat.mul i (Nat.sub 11 i)) 2) (Nat.sub (Nat.sub j i) 1)

/-- The vertices `i` and `j` are adjacent in the graph `m`. -/
noncomputable def adj (m i j : Nat) : Bool :=
  cond (Nat.blt i j) (bit m (pidx i j)) (cond (Nat.blt j i) (bit m (pidx j i)) false)

/-- The number of edges of the graph `m`. -/
noncomputable def pc15 (m : Nat) : Nat :=
  bitN m 0 + bitN m 1 + bitN m 2 + bitN m 3 + bitN m 4 + bitN m 5 + bitN m 6 + bitN m 7 + bitN m 8
    + bitN m 9 + bitN m 10 + bitN m 11 + bitN m 12 + bitN m 13 + bitN m 14

/-! ## Two triangles -/

/-- The side of the vertex `i`: `true` for the vertex `0` and its neighbours. -/
noncomputable def side (m i : Nat) : Bool := Nat.beq i 0 || adj m 0 i

noncomputable def sideN (m i : Nat) : Nat := cond (side m i) 1 0

/-- Equality of truth values. -/
noncomputable def eqB (a b : Bool) : Bool := cond a b (!b)

/-- The vertices `i` and `j` are adjacent if and only if they lie on the same side. -/
noncomputable def pairOk (m i j : Nat) : Bool := eqB (adj m i j) (eqB (side m i) (side m j))

/-- The graph `m` consists of two disjoint triangles. -/
noncomputable def twoTri (m : Nat) : Bool :=
  Nat.beq (sideN m 0 + sideN m 1 + sideN m 2 + sideN m 3 + sideN m 4 + sideN m 5) 3
    && pairOk m 0 1 && pairOk m 0 2 && pairOk m 0 3 && pairOk m 0 4 && pairOk m 0 5 && pairOk m 1 2
    && pairOk m 1 3 && pairOk m 1 4 && pairOk m 1 5 && pairOk m 2 3 && pairOk m 2 4 && pairOk m 2 5
    && pairOk m 3 4 && pairOk m 3 5 && pairOk m 4 5

/-! ## Four pairwise adjacent vertices -/

noncomputable def k4Ok (m a b c d : Nat) : Bool :=
  Nat.blt a b && Nat.blt b c && Nat.blt c d && Nat.blt d 6 && adj m a b && adj m a c && adj m a d
    && adj m b c && adj m b d && adj m c d

/-! ## Weighted diagonal dominance -/

/-- The weight of the vertex `i`. -/
noncomputable def zv (Z i : Nat) : Nat := Nat.land (Nat.shiftRight Z (Nat.mul 8 i)) 255

/-- The contribution of the vertex `j` to the row of the vertex `i`. -/
noncomputable def term (m Z w i j : Nat) : Nat :=
  cond (Nat.beq j i || Nat.beq j w) 0 (cond (adj m i j) (Nat.mul 21 (zv Z j)) (zv Z j))

/-- The inequality of the row of the vertex `i`. -/
noncomputable def rowOk (m Z w i : Nat) : Bool :=
  Nat.beq i w
    || Nat.blt (term m Z w i 0 + term m Z w i 1 + term m Z w i 2 + term m Z w i 3 + term m Z w i 4
        + term m Z w i 5) (Nat.mul 40 (zv Z i))

noncomputable def hOk (m Z w : Nat) : Bool :=
  Nat.blt w 6 && rowOk m Z w 0 && rowOk m Z w 1 && rowOk m Z w 2 && rowOk m Z w 3 && rowOk m Z w 4
    && rowOk m Z w 5

/-! ## The table -/

/-- The check of the graph `m` with the certificate `c`. -/
noncomputable def certOk (m c : Nat) : Bool :=
  cond (Nat.beq (Nat.land c 7) 0) (twoTri m)
    (cond (Nat.beq (Nat.land c 7) 1)
      (k4Ok m (Nat.land (Nat.shiftRight c 3) 7) (Nat.land (Nat.shiftRight c 6) 7)
        (Nat.land (Nat.shiftRight c 9) 7) (Nat.land (Nat.shiftRight c 12) 7))
      (hOk m (Nat.shiftRight c 6) (Nat.land (Nat.shiftRight c 3) 7)))

/-- The certificate of the graph `m` in the table. -/
noncomputable def entry (table m : Nat) : Nat :=
  Nat.land (Nat.shiftRight table (Nat.mul 56 m)) 72057594037927935

/-- The check of the graph `m`: it does not have six edges, or its certificate is accepted. -/
noncomputable def stepOk (table m : Nat) : Bool := !(Nat.beq (pc15 m) 6) || certOk m (entry table m)

/-- **The check of all graphs.** The graphs are the numbers `256 hi + lo` with `hi < 128` and `lo < 256`. -/
noncomputable def graphOk (table : Nat) : Bool :=
  CAP.Enum.allBelow (fun hi => CAP.Enum.allBelow (fun lo => stepOk table (Nat.add (Nat.mul 256 hi) lo)) 256) 128

end S3N6.Graph
