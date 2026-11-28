"""Certificates of the graph lemma for six points on S^3 (cell I).

A graph on the vertices 0..5 is a mask of 15 bits (bit pidx(i,j) for the pair i < j, lexicographic order).
For every graph with exactly six edges one of the following holds:
  T  two triangles:  with side(i) = (i == 0 or adj(0,i)):  three vertices on each side, adj(i,j) <-> side(i) == side(j)
  K  four pairwise adjacent vertices a < b < c < d
  H  a vertex w and positive integers z_i (i != w) with
        21 * sum_{j ~ i, j != w} z_j + sum_{j !~ i, j not in {i, w}} z_j < 40 * z_i     for all i != w.
The certificate of a graph is a number: 0 for T; for K: 1 + 8 * (a + 8 b + 64 c + 512 d); for H: 2 + 8 * (w + 8 * Z),
Z = sum z_i 256^i.
"""
import itertools, json, sys
import numpy as np
PAIRS = list(itertools.combinations(range(6), 2))
PIDX = {p: k for k, p in enumerate(PAIRS)}
def adj(m, i, j):
    if i == j: return False
    return (m >> PIDX[(min(i, j), max(i, j))]) & 1 == 1
def two_tri(m):
    side = [i == 0 or adj(m, 0, i) for i in range(6)]
    if sum(side) != 3: return False
    return all(adj(m, i, j) == (side[i] == side[j]) for i, j in PAIRS)
def k4(m):
    for q in itertools.combinations(range(6), 4):
        if all(adj(m, a, b) for a, b in itertools.combinations(q, 2)):
            return q
    return None
def h_ok(m, w, z):
    for i in range(6):
        if i == w: continue
        s = 0
        for j in range(6):
            if j == i or j == w: continue
            s += 21 * z[j] if adj(m, i, j) else z[j]
        if not s < 40 * z[i]: return False
    return True
def find_h(m):
    best = None
    for w in range(6):
        idx = [i for i in range(6) if i != w]
        C = np.array([[0 if i == j else (21 / 40 if adj(m, i, j) else 1 / 40) for j in idx] for i in idx])
        rho = max(abs(np.linalg.eigvals(C)))
        if rho >= 1: continue
        if best is None or rho < best[0]:
            best = (rho, w, C, idx)
    if best is None: return None
    rho, w, C, idx = best
    zf = np.linalg.solve(np.eye(5) - C, np.ones(5))
    for scale in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 100, 200):
        zi = [max(1, int(round(v / min(zf) * scale))) for v in zf]
        if max(zi) > 255: break
        z = [0] * 6
        for k, i in enumerate(idx): z[i] = zi[k]
        if h_ok(m, w, z): return (w, z, rho)
    return None
out, stats, worst = [], dict(T=0, K=0, H=0, none=0), 0
for m in range(1 << 15):
    if bin(m).count("1") != 6: continue
    if two_tri(m):
        stats["T"] += 1; out.append((m, 0)); continue
    h = find_h(m)
    if h is not None:
        w, z, rho = h
        worst = max(worst, rho)
        stats["H"] += 1
        Z = sum(z[i] << (8 * i) for i in range(6))
        out.append((m, 2 + 8 * (w + 8 * Z))); continue
    q = k4(m)
    if q is not None:
        a, b, c, d = q
        stats["K"] += 1; out.append((m, 1 + 8 * (a + 8 * b + 64 * c + 512 * d))); continue
    stats["none"] += 1
    print("NO CERTIFICATE", m, [p for p in PAIRS if adj(m, *p)])
print(stats, "largest spectral radius of a comparison matrix:", worst, "max z:", max(((c >> 6) >> (8 * i)) & 255 for m, c in out if c & 7 == 2 for i in range(6)))
json.dump(out, open(sys.argv[1], "w"))
