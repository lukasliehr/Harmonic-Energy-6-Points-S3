# Certificates

The numerical certificates of the proof, in two forms.

| Path | Contents |
| --- | --- |
| [Cells](Cells), [Graph](Graph), [Theorem](Theorem) | The certificates as 63 Lean modules with 7.6 MB of source: exact data, the evaluations of the checkers in the Lean kernel, and the theorems that follow. These modules are the library `Certificates` of the [lakefile](../lakefile.toml), and `lake build` compiles them. |
| [Source](Source) | The certificates from which the Lean modules were generated: exact data in JSON, with the programs that check them without Lean and the programs that wrote the Lean modules. `lake build` does not read this folder. |

## The Lean modules

The computational part of the proof consists of five statements, (C1) to (C5); they are stated in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), Section 2. Each of
them is established by certificates: exact data on which the Lean kernel evaluates a checker, a function
with values in `Bool`. The checkers and the theorems that derive a mathematical statement from an accepted
check are in [LeanCode](../LeanCode). No module uses `native_decide` or `sorry`.

| Folder | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| [Cells](Cells) | (C2), (C3), (C4): six typed three-point certificates, one for each cell of the smallest inner product. Each bounds the energy, or the energy minus a penalty, on the configurations of its claim | 61 | `N6Cert.CI.bound`, `N6Cert.CII0.bound`, …, `N6Cert.CII3.bound`, `N6Cert.CIII.bound` |
| [Graph](Graph) | (C5): the table of the graph lemma, a certificate for each of the 5005 graphs with six edges on six vertices | 1 | `N6Cert.G6.graph_ok` |
| [Theorem](Theorem) | the hypotheses of the analytic part, and the theorem | 1 | `N6A.cellI`, `N6A.cellII0`, …, `N6A.cellIII`, `N6A.harmonic6` |

The certificate of the statement (C1), the separation of the points, consists of a polynomial of degree 2
with two polynomial identities. It is contained, with its proof, in the library file
[LeanCode/S3N6/Separation.lean](../LeanCode/S3N6/Separation.lean).

## Data modules and statement modules

A **data module** contains natural numbers in hexadecimal notation (`hex% "…"`), a few definitions that
arrange them, and theorems of the form `check data = true := by decide +kernel`: the Lean kernel evaluates
the checker on the data. There are 56 data modules with 772 such theorems. A data module imports the
checkers and the reader of the numerals only, and no file of Mathlib.

A **statement module** applies the soundness theorems of the library to the checks of the data modules and
obtains statements about configurations of points. Comparisons of small data are evaluated by the kernel
there as well (24 evaluations). It ends with a test that its theorem depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only (`#guard_msgs in #print axioms …`). The statement modules are the
files to read:

| Module | Contents |
| --- | --- |
| [Cells/CIS.lean](Cells/CIS.lean), [Cells/CII0S.lean](Cells/CII0S.lean), …, [Cells/CIIIS.lean](Cells/CIIIS.lean) | For each certificate the theorem `bound`: for six points of the unit sphere with classes such that the inner product of every pair of distinct points lies in the interval of its pair type, the sum of the potentials $1/(2-2t)$ minus the penalties exceeds the bound of the certificate. The theorems `pot00`, `pot01`, `pot11` write the penalties out. |
| [Theorem/N6A.lean](Theorem/N6A.lean) | The comparison of the claims and of the penalties of the six certificates with the hypotheses of the analytic part (`cellI`, …, `cellIII`); then `N6A.harmonic6 : S3N6.Harmonic6`. |

Every Lean file below this folder is a module of the Lake library `Certificates`; the module
`Certificates.Cells.CID` is the file `Cells/CID.lean`. The header of a module names the program that wrote
it; these programs are in [Source/convert](Source/convert). Nothing in the verification depends on them:
Lean checks the modules as they are.

## The modules of a cell certificate

`<L>` is one of `I`, `II0`, `II1`, `II2`, `II3`, `III`, and `<abc>` is a triple type: three classes
`a ≤ b ≤ c` of the points of a triple.

| Module | Contents |
| --- | --- |
| `C<L>D` | The parameters; the rooted blocks with their Gram matrices (`gram<a>_<k>`); the class without points (`ph_ok`); the domain; the sign conditions of the pair types, with the penalties (`signs_ok`, `qdig<ab>`); the claim (`claim_ok`); the triple types with their constants, the domain check (`dom_ok`) and the bound (`bound_ok`). |
| `C<L>T<abc>` | For the triple type `abc`: the box of its three inner products, the Bernstein coefficients of its slack and of the Gram determinant on the box as two packed numbers, and the checks that they belong to the polynomials of the certificate (`h<abc>_ok`, `g<abc>_ok`, `pre<abc>_ok`). |
| `C<L>T<abc>P<k>` | The subdivision tree of the triple type in parts: every theorem `p<abc>_<i>` is the evaluation of the checker `CAP.BernPair.partOk` on one part of the tree. |
| `C<L>S` | The statement module. |

The slack of a triple type is nonnegative wherever the Gram determinant of the three inner products is
nonnegative. A leaf of a subdivision tree is a box on which the Bernstein coefficients of the slack plus a
multiple of those of the Gram determinant are nonnegative, or a box on which the Gram determinant is
negative. The 16 triple types of the six certificates have 7411 leaves of the first kind and 726 of the
second, in 528 parts.

## Tables

| File | Contents |
| --- | --- |
| [Cells/certificates.tsv](Cells/certificates.tsv) | One line for each of the six certificates: its modules, the certificate of the source, the sizes of its classes, its degrees, its size, the number of kernel evaluations and its bound. |
| [Cells/types.tsv](Cells/types.tsv) | One line for each of the 16 triple types: the number of triples of the type, its constant, and the size of its subdivision tree. |

The bounds of the four certificates of the cells II are $13/2$. The bounds of the cells I and III,
$13/2-2.324\cdot10^{-6}$ and $13/2-7.3516\cdot10^{-5}$, are bounds for the energy minus the penalties; the
analytic part turns them into the statement that a configuration of energy at most $13/2$ in these cells
is close to one of the two minimizers. The tables are not read by Lean.
