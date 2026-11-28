# Source of the certificates

The certificates of the proof as they were computed, before they were rewritten into Lean modules, and the
programs that rewrote them. `lake build` does not read this folder, and nothing in the verification depends
on it: Lean checks the modules of [Cells](../Cells) and [Graph](../Graph) as they are.

| Path | Contents |
| --- | --- |
| [certificates](certificates) | The data: the separation certificate `LP_N6.json` and the six cell certificates `N6_*.cert.json`, exact integers and rational numbers in JSON. |
| [checker](checker) | The programs that check these data without Lean, in exact rational arithmetic and, for the slack of the cells, in floating point with outward rounding: `lp3.py` (separation), `verify3.py` (cell certificates), `graphs6.py` (graph lemma), `local3.py` (local theorem), `assemble.py` (the conditions of the final argument). |
| [reports](reports) | For every cell certificate the constants that `verify3.py` proved for its triple types. The conversion reads them as targets; Lean proves its own constants. |
| [convert](convert) | The programs that wrote the Lean modules of [Cells](../Cells) and [Graph](../Graph) and computed the numbers of [LeanCode/S3N6/Separation.lean](../../LeanCode/S3N6/Separation.lean). |

## The certificates

| File | Cell | Classes | Penalty |
| --- | --- | --- | --- |
| `LP_N6.json` | separation: energy at most $13/2$ implies that all inner products are below $17/50$ | | |
| `N6_I_pen1_50.cert.json` | I: smallest inner product at least $-7/10$ | 6 | $\tfrac1{50}\,t^2(t+\tfrac12)^2$ |
| `N6_II_0.cert.json` | II₀: smallest inner product in $[-99/100,-24/25]$ | 2, 4 | none |
| `N6_II_1.cert.json` | II₁: in $[-24/25,-9/10]$ | 2, 4 | none |
| `N6_II_2.cert.json` | II₂: in $[-9/10,-4/5]$ | 2, 4 | none |
| `N6_II_3.cert.json` | II₃: in $[-4/5,-7/10]$ | 2, 4 | none |
| `N6_III_pen1_20.cert.json` | III: smallest inner product at most $-99/100$ | 2, 4 | pair $\tfrac1{20}(1+t)$; pair–rest $\tfrac1{20}t^2$; rest–rest $\tfrac1{20}(t+\tfrac13)^2$ |

In the cells with the classes 2, 4 the class of two points is the pair that attains the smallest inner
product. A cell certificate (format `t3-cert-1`) contains the sizes of the classes, the intervals of the
inner products of the pair types, the penalties, integer matrices `L` with the rooted blocks
`F = L Lᵀ / 2^80` in the basis of the Chebyshev polynomials of the intervals, and the integer coefficients
of the free shares. The class `Book` of `checker/verify3.py` defines the meaning of the fields; the
function `check` of `checker/lp3.py` defines that of `LP_N6.json`. All floating-point numbers in the files
are information of the search and are not read. The comments of the programs refer to the sections of the
text from which the proof was formalized; that text is not part of this repository, and the arguments are
stated in [AnalyticArguments](../../AnalyticArguments).

## From the certificates to the Lean modules

The Lean checkers of [LeanCode/CAP](../../LeanCode/CAP) read natural numbers and verify polynomial
identities and sign conditions exactly. The potential $1/(2-2t)$ is not a polynomial, and the source
verifies the slack of a triple type by a subdivision in floating point. The conversion therefore changes
the certificates; the Lean theorems state what the converted data prove.

| Program | What it does |
| --- | --- |
| `convert/n6norm.py` | The normal form of a cell certificate: rooted blocks `F = Y Yᵀ / 4^44` in the basis of the monomials with integer matrices `Y` (converted exactly, then rounded); dyadic shares; for every pair type a polynomial minorant of $1/(2-2t)$ on its interval (Hermite interpolation, degree 12 or 16) minus the penalty with a dyadic weight just below that of the source; dyadic boxes around the intervals; one further class without points, which removes the terms of the root from the share equation, as in the source. |
| `convert/bernpair.py` | For every triple type a subdivision tree of the box of the three inner products, with exact integer arithmetic: on every leaf the Bernstein coefficients of the slack plus a multiple of those of the Gram determinant are nonnegative, or the Gram determinant is negative. The reference of the Lean checker `CAP.BernPair`. |
| `convert/n6ref.py` | The references of the other Lean checks of a cell. |
| `convert/n6cert.py`, `convert/n6pot.py` | The Lean modules of a cell: every check is first run in Python on the numbers that are written. |
| `convert/graphcert.py`, `convert/graphlean.py` | The certificates of the 5005 graphs with six edges on six vertices and the module [Graph/G6.lean](../Graph/G6.lean), after a run of the reference of the checker. |
| `convert/sepcert.py` | The two identities of the separation certificate: the decomposition of $1-(2-2t)\,g(t)$ on $[-1,1]$ and the Bernstein coefficients of $1-(2-2t)(g(t)+\chi)$ on $[17/50,1]$. |
| `convert/make_all.sh` | Runs all of them. |

The conversion lowers the constants of the source by $10^{-8}$ (cell I) or $10^{-6}$ (cells II and III).
The resulting bounds are $13/2-2.33\cdot10^{-6}$ for cell I, between $13/2+8.2\cdot10^{-4}$ and
$13/2+2.2\cdot10^{-3}$ for the cells II, and $13/2-7.36\cdot10^{-5}$ for cell III; the bounds of the cells I
and III are bounds for the energy minus the penalties.

The programs need Python 3 with `numpy` and `python-flint`, and the package `certgen` of the repository
[Lean4CAP](https://github.com/lukasliehr/Lean4CAP), which contains the Python references of the checkers of
`LeanCode/CAP`:

```sh
PYTHON=/path/to/python LEAN4CAP=/path/to/Lean4CAP bash Certificates/Source/convert/make_all.sh
```
