# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the analytic arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has a computational part and an analytic part.

* Section 2 states the five statements (C1) to (C5) of the computational part: the separation of
  the points, the certificates of the six cells, and the table of the graphs with six edges. It
  states the bound behind the certificates of the cells as a theorem about points of the
  three-sphere and describes what the Lean kernel checks. The certificates are those of
  [Certificates](../Certificates).
* Section 3 contains the analytic arguments, the statements (A1) to (A11): the two minimizers and
  their energy; the labelling; the Taylor expansion of the potential and the quadratic form of the
  Gram matrix; the two local theorems; the graph lemma; rigidity; the case distinction by the
  smallest inner product. The Lean files are those of [LeanCode/S3N6](../LeanCode/S3N6).
* Section 4 lists the parts of the proof in Lean.

## The computational statements

| Label | Statement | Lean |
| --- | --- | --- |
| (C1) | Separation: six distinct points of $S^3$ with energy at most $13/2$ have all inner products below $T = 17/50$. | `S3N6.separation` |
| (C2) | The cell I: if all inner products $t$ lie in $[-7/10, T]$, then the energy exceeds $13/2 - 1/400000$ plus $1/201$ times the sum of $t^2(2t+1)^2$. | `N6A.cellI : S3N6.CellI`, from `N6Cert.CI.bound` |
| (C3) | The four cells II: if the smallest inner product lies in one of the intervals $[-99/100, -24/25]$, $[-24/25, -9/10]$, $[-9/10, -4/5]$, $[-4/5, -7/10]$ and all inner products are at most $T$, then the energy exceeds $13/2$. | `N6A.cellII0`, …, `N6A.cellII3 : S3N6.CellII …`, from `N6Cert.CII<k>.bound` |
| (C4) | The cell III: if the points $0$, $1$ have an inner product $t_{01} \le -99/100$ and all inner products are at most $T$, then the energy exceeds $13/2 - 1/13000$ plus $1/21$ times a penalty that vanishes at the configuration $A$. | `N6A.cellIII : S3N6.CellIII`, from `N6Cert.CIII.bound` |
| (C5) | Every graph with six vertices and six edges consists of two triangles, or contains four pairwise adjacent vertices, or has a weighted diagonal dominance certificate. | `N6Cert.G6.graph_ok` |

## The analytic statements

| Label | Statement | Lean (namespace `S3N6`) |
| --- | --- | --- |
| (A1) | $A$ and $B$ consist of six distinct points of $S^3$, both have the energy $13/2$, and they are not congruent. | `ip_confA`, `ip_confB`, `energy_confA`, `energy_confB`, `not_congruent_AB` |
| (A2) | The energy does not depend on the labelling and is invariant under isometries; a pair with the smallest inner product can be moved to the labels $0$, $1$. | `energy_comp_perm`, `energy_of_congruent`, `exists_min_pair`, `exists_perm_pair` |
| (A3) | The Taylor expansion of the potential $1/(2-2t)$ with the exact remainder, and five lower bounds that follow from it. | `pot_ge`, `pot_ge_half`, `pot_ge_zero`, `pot_ge_neg_one`, `pot_ge_zero'`, `pot_ge_third` |
| (A4) | The quadratic form of the Gram matrix; two bounds for the form of a perturbation. | `norm_sq_eq_Q6`, `inner_eq_B6`, `prod_bound`, `frob_bound` |
| (A5) | Linear algebra in $\mathbb{R}^4$: four vectors without a relation span, five vectors are dependent, two families with the same Gram matrix differ by a linear isometry. | `exists_comb4`, `exists_dep6`, `exists_isometry_of_gram` |
| (A6) | The local theorem at $B$: if all inner products are within $1/40$ of those of $B$, then the energy is at least $13/2$ plus $1/200$ times the sum of the squares of the deviations. | `local_B`, `eq_of_devB` |
| (A7) | The local theorem at $A$: if the sum of the squares of the deviations from $A$ is at most $9/5000$, then the energy is at least $13/2$ plus $1/50$ times this sum. | `local_A`, `nearA_of`, `eq_of_devA` |
| (A8) | The cell I: every inner product lies within $1/40$ of $0$ or of $-1/2$, and exactly six of them lie near $-1/2$. | `dich`, `pair_count` |
| (A9) | The graph lemma: after a relabelling these six pairs form two triangles. | `k4_contra`, `h_contra`, `exists_perm_side`, `nearB_of_graph` |
| (A10) | Rigidity: six points with the inner products of $A$, or of $B$, arise from the configuration by a linear isometry. | `congruent_of_gramA`, `congruent_of_gramB`, `congruent_A_of_dev`, `congruent_B_of_dev` |
| (A11) | The assembly: the case distinction by the smallest inner product, and the theorem. | `caseIII`, `caseI`, `main_of_cells`, `harmonic6_of_cells`, `N6A.harmonic6` |
