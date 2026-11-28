"""Class I of the proof for six points: which graphs can be the graph of the pairs with inner product near -1/2 ?

Let all inner products of six unit vectors of R^4 lie within delta of -1/2 (edges) or of 0 (the other pairs), and let the
graph have exactly six edges (this follows from the energy and from |sum x_i|^2 >= 0, see PROOF.md).  The Gram matrix is
G = G_Gamma + D with G_Gamma = I - A/2 (A the adjacency matrix) and |D_ij| <= delta, so the spectral norm of D is at
most 5 delta.  G is positive semidefinite of rank <= 4: its two smallest eigenvalues vanish.  By Weyl's inequality the
graph Gamma is impossible if
      G_Gamma - s I has at least five positive eigenvalues      (then the fifth eigenvalue of G is positive), or
      G_Gamma + s I has a negative eigenvalue                    (then G has a negative eigenvalue),      s = 5 delta.
The program checks this for all 5005 graphs with six edges, exactly (inertia by rational elimination), and prints the
graphs that survive.  usage: graphs6.py DELTA      (rational, e.g. 27/1250)
"""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np


def inertia(A):
    """(positive, negative, zero) eigenvalue counts of a symmetric rational matrix (exact, congruence pivoting)."""
    n = len(A)
    M = [list(r) for r in A]
    alive = list(range(n))
    pos = neg = 0
    while alive:
        p = next((i for i in alive if M[i][i] != 0), None)
        if p is None:
            # all diagonal entries vanish: use a 2 x 2 pivot (i, j) with M[i][j] != 0, which contributes one +, one -
            pr = next(((i, j) for i in alive for j in alive if i < j and M[i][j] != 0), None)
            if pr is None:
                return pos, neg, len(alive)
            i, j = pr
            # replace e_i by e_i + e_j: then the diagonal entry is 2 M[i][j] != 0
            for k in range(n):
                M[i][k] += M[j][k]
            for k in range(n):
                M[k][i] += M[k][j]
            continue
        d = M[p][p]
        if d > 0:
            pos += 1
        else:
            neg += 1
        rest = [i for i in alive if i != p]
        for i in rest:
            f = M[i][p] / d
            if f != 0:
                for j in rest:
                    M[i][j] -= f * M[p][j]
        alive = rest
    return pos, neg, 0


def survivors(delta):
    """The six-edge graphs that are not excluded, with their classes (degree sequence, approximate spectrum)."""
    s = 5 * delta
    pairs = list(itertools.combinations(range(6), 2))
    surv, classes = [], {}
    for edges in itertools.combinations(pairs, 6):
        G = [[Fr(int(i == j)) for j in range(6)] for i in range(6)]
        for (i, j) in edges:
            G[i][j] = G[j][i] = Fr(-1, 2)
        Gm = [[G[i][j] - (s if i == j else 0) for j in range(6)] for i in range(6)]
        Gp = [[G[i][j] + (s if i == j else 0) for j in range(6)] for i in range(6)]
        if inertia(Gm)[0] >= 5 or inertia(Gp)[1] >= 1:
            continue
        deg = [0] * 6
        for (i, j) in edges:
            deg[i] += 1
            deg[j] += 1
        ev = np.round(np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in G])), 4)
        classes.setdefault((tuple(sorted(deg)), tuple(ev)), []).append(edges)
        surv.append(edges)
    return surv, classes


def is_two_triangles(edges):
    """True if the six edges form two vertex-disjoint triangles on the six vertices."""
    adj = {v: set() for v in range(6)}
    for (i, j) in edges:
        adj[i].add(j)
        adj[j].add(i)
    return len(set(edges)) == 6 and all(len(adj[v]) == 2 and all(adj[v] - {w} <= adj[w] for w in adj[v]) for v in range(6))


def lemma(delta, verbose=True):
    """True if every surviving graph consists of two disjoint triangles (and all ten such graphs survive)."""
    surv, classes = survivors(delta)
    ok = len(surv) == 10 and all(is_two_triangles(e) for e in surv)
    if verbose:
        print(f"delta = {delta} ({float(delta):.5f}), s = 5 delta = {float(5 * delta):.4f}: {len(surv)} of 5005 graphs with six edges survive")
        for (deg, ev), lst in classes.items():
            print(f"   degrees {deg}, eigenvalues of G_Gamma {ev}: {len(lst)} labelled graphs, e.g. {lst[0]}")
        print("RESULT: the survivors are exactly the 10 labelled copies of two disjoint triangles" if ok else "RESULT: other graphs survive")
    return ok


if __name__ == "__main__":
    sys.exit(0 if lemma(Fr(sys.argv[1])) else 1)
