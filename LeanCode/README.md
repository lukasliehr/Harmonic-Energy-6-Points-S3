# LeanCode

The Lean code of the verification: the statement, the checkers with their soundness theorems, and
the analytic part of the proof. The certificates on which the checkers run are the Lean modules of
[Certificates](../Certificates). The folder is the source directory of three Lake libraries; the
module `S3N6.Statement` is the file `S3N6/Statement.lean`.

| Path | Files | Lines | Contents |
| --- | ---: | ---: | --- |
| [S3N6](S3N6), [S3N6.lean](S3N6.lean) | 12 | 2,738 | The theorem for six points on the three-sphere: statement, separation certificate, checker of the graph lemma, analytic part. |
| [CAP](CAP) | 55 | 14,453 | Checkers for the Lean kernel with their soundness theorems. |
| [CAPNumeral](CAPNumeral), [CAPNumeral.lean](CAPNumeral.lean) | 2 | 78 | The notation `hex% "…"` for large natural numbers. |

## How a computational statement is verified

A *checker* is a function with values in `Bool` that computes with natural numbers. Its
*soundness theorem* states what follows mathematically if the checker returns `true`. A module of
[Certificates](../Certificates) contains data and the theorem `checker data = true`, which the
Lean kernel proves by evaluating the checker (`decide +kernel`).

The checkers are the files [CAP/Core/Packed.lean](CAP/Core/Packed.lean),
[CAP/UniPos/Kernel.lean](CAP/UniPos/Kernel.lean), [CAP/UniPos/PolyKernel.lean](CAP/UniPos/PolyKernel.lean),
[CAP/Subdivision/BernKernel.lean](CAP/Subdivision/BernKernel.lean),
[CAP/Subdivision/PairKernel.lean](CAP/Subdivision/PairKernel.lean),
[CAP/Wsos/Kernel.lean](CAP/Wsos/Kernel.lean), [CAP/Wsos/Cert.lean](CAP/Wsos/Cert.lean),
[CAP/Wsos/CertKernel.lean](CAP/Wsos/CertKernel.lean),
[CAP/Wsos/TensorKernel.lean](CAP/Wsos/TensorKernel.lean),
[CAP/Wsos/ExclKernel.lean](CAP/Wsos/ExclKernel.lean), [CAP/Enum/Kernel.lean](CAP/Enum/Kernel.lean) and
[S3N6/GraphKernel.lean](S3N6/GraphKernel.lean). They import no file of Mathlib, so that a module with
data loads in a fraction of a second.

No file uses `native_decide`, `sorry` or an additional axiom. The files of the folder `S3N6` with the
main steps test during the build that their theorems depend on the axioms `propext`, `Classical.choice`
and `Quot.sound` only (`#guard_msgs in #print axioms …`).

## The folder S3N6

The labels (C1) to (C5) and (A1) to (A11) are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

| File | Contents |
| --- | --- |
| [Statement.lean](S3N6/Statement.lean) | The theorem as a proposition, `S3N6.Harmonic6`, with the definitions of the energy, of congruence and of the two configurations. It imports two files of Mathlib only. |
| [Separation.lean](S3N6/Separation.lean) | (C1): the certificate of the linear programming bound and the theorem `S3N6.separation`. |
| [Basic.lean](S3N6/Basic.lean) | (A2), (A3), (A4): the energy in terms of the inner products; the energy does not depend on the labelling; a pair with the smallest inner product; the quadratic form of the Gram matrix of six unit vectors (`Q6`, `B6`); the Taylor expansion of the potential with the exact remainder (`pot_ge`); the bound of a perturbation by its sum of squares (`frob_bound`). |
| [Linear.lean](S3N6/Linear.lean) | (A5): linear algebra in $\mathbb{R}^4$: four vectors without a linear relation span the space; five vectors are linearly dependent; two families with the same Gram matrix differ by a linear isometry (`exists_isometry_of_gram`). |
| [LocalB.lean](S3N6/LocalB.lean) | (A6): the local theorem at the configuration B, `S3N6.local_B`: if all inner products are within $1/40$ of those of B, then the energy is at least $13/2$ plus $1/200$ times the sum of the squares of the deviations. |
| [LocalA.lean](S3N6/LocalA.lean) | (A7): the local theorem at the configuration A, `S3N6.local_A`: if the sum of the squares of the deviations from the inner products of A is at most $9/5000$, then the energy is at least $13/2$ plus $1/50$ times this sum. |
| [GraphKernel.lean](S3N6/GraphKernel.lean) | (C5): the checker of the graph lemma, `S3N6.Graph.graphOk`, for the table of [Certificates/Graph/G6.lean](../Certificates/Graph/G6.lean). |
| [Graph.lean](S3N6/Graph.lean) | (A8), (A9): the graph lemma, `S3N6.nearB_of_graph`: the soundness of the checker, the number of the edges, the two contradictions (`k4_contra`, `h_contra`), and the relabelling for two triangles. |
| [Configs.lean](S3N6/Configs.lean) | (A1), (A10): the configurations A and B: their inner products, their energies $13/2$, rigidity (`congruent_of_gramA`, `congruent_of_gramB`), and `not_congruent_AB`. |
| [Claims.lean](S3N6/Claims.lean) | The two class structures of the cell certificates, and the hypothesis `CAP.Wsos.InClaim` of a certificate from intervals for the inner products. |
| [Main.lean](S3N6/Main.lean) | (C2), (C3), (C4) as propositions (`CellI`, `CellII`, `CellIII`); (A8): the dichotomy `dich`; (A11): the case distinction by the smallest inner product and `S3N6.harmonic6_of_cells`, the theorem from these propositions and the check of the graph lemma. |

## The folder CAP

| Path | Contents |
| --- | --- |
| [Core](CAP/Core) | Vectors and polynomials as packed natural numbers. |
| [UniPos](CAP/UniPos) | The sign of a polynomial in one variable on an interval. |
| [Subdivision](CAP/Subdivision) | The sign of a polynomial in three variables on a box by subdivision in the Bernstein basis (`BernKernel.lean`, `BernSound.lean`), and the sign of a polynomial on the part of a box where a second polynomial is nonnegative: the checker `CAP.BernPair` (`PairKernel.lean`) and its soundness theorem `pair_sound` (`PairSound.lean`). |
| [Wsos](CAP/Wsos) | The typed three-point bound on the three-sphere: the checks of a certificate and of a claim (`Kernel.lean`, `CertKernel.lean`), their soundness, and the theorem `typed_bound`. For the certificates of this proof: rooted forms that exclude the root (`ExclKernel.lean`, `Excl.lean`, `typed_boundX`), the slack of a triple type as the data of the subdivision checker (`TensorKernel.lean`, `Tensor.lean`, `tyHolds_of_pair`), and the bound with penalties for a claim (`EnergyX.lean`, `bound_claimX`). |
| [Schema/LP](CAP/Schema/LP) | The linear programming bound on the three-sphere with a marked pair, `lp_marked`; its kernels as sums of squares. |
| [Schema/ThreePoint](CAP/Schema/ThreePoint) | A lemma on sums over pairs and triples of points. |
| [Enum](CAP/Enum), [Interval](CAP/Interval) | Loops over a range with values in `Bool` (`allBelow`), used by the checker of the graph lemma. |
| [Transport](CAP/Transport) | The name under which the certificate modules import `hex%`. |

`hex% "1f"` denotes the same natural number as `0x1f` and is read in time that is linear in its
length up to a logarithmic factor. The reader is an elaborator, which Lake compiles to native
code; it only produces a numeral, and the kernel checks every theorem about that numeral.

## Names in the comments

The files of the folder `CAP` were developed in the repository
[Lean4CAP](https://github.com/lukasliehr/Lean4CAP), which contains the verification of several theorems,
and their comments use its names.

| Name | Meaning |
| --- | --- |
| `T8`, `S3N9` | The theorem for nine points on the three-sphere, for which the typed three-point checkers were written. |
| the source; `lma:…`, `prop:…`, `thm:…`, `def:…` | The text from which a proof was formalized, and the labels of its statements. For this theorem the arguments are stated in [AnalyticArguments](../AnalyticArguments). |
| `E2`, `E3`, `E5`, …; the schemas `S1` to `S4` | Kinds of checkers of the library, for example `E3` for the sign of a polynomial and `E5` for finite enumeration, and kinds of certificates: `S1` the linear programming bound, `S3` the typed three-point bound. |
| generated modules, data modules, statement modules; `N6Cert`, `N6A` | The modules of [Certificates](../Certificates) and their namespaces. |
| `certgen/…`, `bernpair.py`, `n6cert.py`, … | The Python references of the checkers and the programs that wrote the certificate modules; the latter are in [Certificates/Source/convert](../Certificates/Source/convert). |

## Differences from the development repository

The folder `CAP` contains the files of the library of Lean4CAP that the proof imports, unchanged, and
seven files that were written for this proof: `Subdivision/PairKernel.lean`, `Subdivision/PairSound.lean`,
`Wsos/TensorKernel.lean`, `Wsos/Tensor.lean`, `Wsos/ExclKernel.lean`, `Wsos/Excl.lean` and
`Wsos/EnergyX.lean`.
