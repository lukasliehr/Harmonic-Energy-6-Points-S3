# The minimal harmonic energy of 6 points on S³

This repository contains a Lean 4 formalization of the solution to the minimization problem of the harmonic energy of
$N=6$ points on the sphere $S^3$. The main theorem says that the minimal energy is $\frac{13}{2}$ and
that there are exactly two minimizers: an antipodal pair together with a regular tetrahedron on the
orthogonal great two-sphere, and two equilateral triangles on orthogonal great circles.

![The two minimizers for 6 points on the three-sphere, each in a stereographic projection that rotates about a vertical axis: an antipodal pair with a regular tetrahedron on a sphere, and two linked circles with three points each.](Visualization/two-minimizers.svg)

## Preliminaries

The *harmonic energy* of a configuration $Y=(y_1,\ldots,y_6)$ of six distinct points on the unit
sphere $S^3\subset\mathbb{R}^4$ is

```math
E(Y)=\sum_{1\le i\lt j\le 6}\frac{1}{\lVert y_i-y_j\rVert^{2}}.
```

It is the electrostatic energy of unit charges at the points of $Y$: the potential of a point
charge in $\mathbb{R}^4$ is proportional to $1/r^2$.

In what follows, let $A$ be the configuration that consists of the two points $(0,0,0,\pm1)$ and of
the four points

```math
\tfrac{1}{\sqrt3}(1,1,1,0),\quad \tfrac{1}{\sqrt3}(1,-1,-1,0),\quad \tfrac{1}{\sqrt3}(-1,1,-1,0),\quad \tfrac{1}{\sqrt3}(-1,-1,1,0),
```

an antipodal pair and a regular tetrahedron on the unit sphere of the orthogonal hyperplane. Let $B$ be
the configuration that consists of the six points

```math
(1,0,0,0),\quad \bigl(-\tfrac12,\pm\tfrac{\sqrt3}{2},0,0\bigr),\qquad (0,0,1,0),\quad \bigl(0,0,-\tfrac12,\pm\tfrac{\sqrt3}{2}\bigr),
```

two equilateral triangles on the unit circles of two orthogonal planes.

## Formalized theorem

**Theorem.** The configurations $A$ and $B$ from above have the following properties:

1. Every configuration $Y$ of 6 distinct points on $S^3$ satisfies $E(Y)\ge E(A)=E(B)$, with equality
   if and only if $Y$ arises from $A$ or from $B$ by an orthogonal transformation and a relabelling of
   the points.
2. $A$ and $B$ do not arise from each other in this way: up to orthogonal transformations and
   relabelling there are exactly two minimizers.
3. The minimal energy is $E(A)=E(B)=\frac{13}{2}$.

`harmonic_energy_6_points_S3` is the Lean formulation of this theorem. The following declaration
is from [Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and
imports only Mathlib.

```lean
theorem harmonic_energy_6_points_S3 :
    AreTheMinimizers A B ∧ ¬ Congruent A B ∧ E A = 13 / 2
```

<table><tr><td>

**Dependencies:** The proof of `harmonic_energy_6_points_S3` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/S3N6/Statement.lean](LeanCode/S3N6/Statement.lean): the theorem as a proposition of
  the proof, `S3N6.Harmonic6`.
- [Certificates/Cells/CIS.lean](Certificates/Cells/CIS.lean),
  [Certificates/Cells/CIIIS.lean](Certificates/Cells/CIIIS.lean) and the four modules
  `Certificates/Cells/CII<k>S.lean`: the statements that the proof takes from its six cell
  certificates, the theorems `N6Cert.CI.bound`, `N6Cert.CIII.bound` and `N6Cert.CII<k>.bound`.
- [Certificates/Graph/G6.lean](Certificates/Graph/G6.lean): the table of the graph lemma and its
  check, `N6Cert.G6.graph_ok`.
- [Certificates/Theorem/N6A.lean](Certificates/Theorem/N6A.lean): the theorem
  `N6A.harmonic6 : S3N6.Harmonic6`.
- [LeanCode/S3N6/Main.lean](LeanCode/S3N6/Main.lean): the analytic part,
  `S3N6.harmonic6_of_cells`.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 63 Lean modules with exact data, the kernel checks and the statements that follow from them; and the data from which they were generated. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the analytic arguments. |
| [LeanCode](LeanCode) | The Lean code of the verification: statement, checkers, soundness theorems, analytic part. |
| [Visualization](Visualization) | The animation above, an SVG file of 85 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, run

```sh
lake exe cache get
LEAN_NUM_THREADS=8 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `LEAN_NUM_THREADS` is the number of
modules compiled at a time. With these settings, a complete build on Linux compiles the 134
modules of this repository on top of Mathlib in a little over 2 minutes, which are 12 minutes of
CPU time. The largest module needs 9 GB of memory, a machine with 32 GB suffices for eight
modules at a time, and the `.lake` directory needs about 8 GB of disk space.
