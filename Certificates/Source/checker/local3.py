"""Exact check of the local theorem in Gram form (rational arithmetic only).

Setting: f(t) = 1/(2 - 2t); a configuration X* of N unit vectors of R^4 given by its rational Gram matrix G* (rank 4).
  F'_ij = f'(t*_ij) (i != j), lambda_i = sum_j F'_ij t*_ij, M = F' - diag(lambda).   X* is critical iff M G* = 0.
Theorem checked here, for a rational tau:  if X consists of N unit vectors of R^4 with |<x_i,x_j> - t*_ij| <= tau for
all i < j, then  E(X) - E(X*) >= Phi(delta) >= mu |delta|^2,  delta_ij = <x_i,x_j> - t*_ij,  with an explicit positive
definite rational quadratic form Phi; in particular E(X) >= E(X*), with equality only if X has the Gram matrix G*.

Proof steps (PROOF.md, Section "local theorem"); the program checks every hypothesis exactly:
  (1) G* is positive semidefinite of rank 4 with unit diagonal; M G* = 0; M = V S V^T for a basis V of ker G*.
  (2) G+ (pseudo-inverse of G*) and a lower bound ell for the positive eigenvalues of G*:  G* - ell (I - Pi_ker) >= 0.
  (3) S = S_plus - S_minus with S_plus, S_minus positive semidefinite (rational).
  (4) with rho = (N-1) tau / ell < 1 and kappa_ij = f''(max(t*_ij - tau, -1)):
        Phi(delta) = tr(S_plus V^T D G+ D V) / (2(1+rho)) - tr(S_minus V^T D G+ D V) / (2(1-rho)) + (1/2) sum kappa_ij delta_ij^2
      is positive definite (D = the symmetric matrix with entries delta_ij and zero diagonal), and Phi - mu I >= 0.

usage: local3.py NAME [tau]        NAME in {A6, B6, C7};  without tau the largest tau of a grid is searched
       local3.py NAME sum SIGMA    the same theorem under the hypothesis sum_{i<j} delta_ij^2 <= SIGMA^2
"""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np


# ----------------------------------------------------------------------------- exact linear algebra on lists of Fractions
def mat(rows):
    return [[Fr(x) for x in r] for r in rows]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def tr_(A):
    return [list(r) for r in zip(*A)]


def add(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def eye(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def scal(c, A):
    return [[c * x for x in r] for r in A]


def is_zero(A):
    return all(x == 0 for r in A for x in r)


def inv(A):
    n = len(A)
    M = [list(A[i]) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        d = M[c][c]
        M[c] = [x / d for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def nullspace(A):
    """Basis of the kernel of A (columns of the returned n x r matrix)."""
    n = len(A[0])
    M = [list(r) for r in A]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        d = M[r][c]
        M[r] = [x / d for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    cols = []
    for fc in free:
        v = [Fr(0)] * n
        v[fc] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fc]
        cols.append(v)
    return tr_(cols) if cols else [[] for _ in range(n)]


def psd_rank(A):
    """(is positive semidefinite, rank) of a symmetric rational matrix, by exact elimination with diagonal pivots."""
    n = len(A)
    M = [list(r) for r in A]
    alive = list(range(n))
    rank = 0
    while alive:
        if any(M[i][i] < 0 for i in alive):
            return False, rank
        p = next((i for i in alive if M[i][i] > 0), None)
        if p is None:
            return all(M[i][j] == 0 for i in alive for j in alive), rank
        d = M[p][p]
        rest = [i for i in alive if i != p]
        for i in rest:
            f = M[i][p] / d
            if f != 0:
                for j in rest:
                    M[i][j] -= f * M[p][j]
        alive = rest
        rank += 1
    return True, rank


def is_pd(A):
    ok, r = psd_rank(A)
    return ok and r == len(A)


# ----------------------------------------------------------------------------- the three configurations (Gram matrices)
def gram(name):
    if name == "A6":           # antipodal pair (0,1) and a regular tetrahedron (2..5) in the orthogonal three-space
        N = 6
        G = [[Fr(1) if i == j else Fr(0) for j in range(N)] for i in range(N)]
        G[0][1] = G[1][0] = Fr(-1)
        for i in range(2, 6):
            for j in range(2, 6):
                if i != j:
                    G[i][j] = Fr(-1, 3)
    elif name == "B6":         # two equilateral triangles (0,1,2), (3,4,5) on orthogonal great circles
        N = 6
        G = [[Fr(1) if i == j else (Fr(-1, 2) if i // 3 == j // 3 else Fr(0)) for j in range(N)] for i in range(N)]
    elif name == "C7":         # square = antipodal pairs (0,1), (2,3); equilateral triangle (4,5,6) on the orthogonal great circle
        N = 7
        G = [[Fr(1) if i == j else Fr(0) for j in range(N)] for i in range(N)]
        G[0][1] = G[1][0] = G[2][3] = G[3][2] = Fr(-1)
        for i in range(4, 7):
            for j in range(4, 7):
                if i != j:
                    G[i][j] = Fr(-1, 2)
    else:
        raise ValueError(name)
    return G


def f0(t):
    return 1 / (2 - 2 * t)


def f1(t):
    return 2 / (2 - 2 * t) ** 2


def f2(t):
    return 8 / (2 - 2 * t) ** 3


class Local:
    def __init__(self, name, ell=Fr(3, 2), verbose=True):
        self.name = name
        G = self.G = gram(name)
        N = self.N = len(G)
        ok, rk = psd_rank(G)
        assert ok and rk == 4 and all(G[i][i] == 1 for i in range(N)), "G* must be a Gram matrix of unit vectors of R^4"
        self.E = sum(f0(G[i][j]) for i in range(N) for j in range(i + 1, N))
        Fp = [[(f1(G[i][j]) if i != j else Fr(0)) for j in range(N)] for i in range(N)]
        lam = [sum(Fp[i][j] * G[i][j] for j in range(N)) for i in range(N)]
        M = self.M = [[Fp[i][j] - (lam[i] if i == j else 0) for j in range(N)] for i in range(N)]
        assert is_zero(mul(M, G)), "X* is not critical"
        V = self.V = nullspace(G)                      # N x r
        r = self.r = len(V[0])
        assert r == N - 4
        VtV_inv = inv(mul(tr_(V), V))
        S = self.S = mul(mul(VtV_inv, mul(tr_(V), mul(M, V))), VtV_inv)
        assert is_zero(add(mul(mul(V, S), tr_(V)), M, -1)), "M = V S V^T fails"
        Pi = mul(mul(V, VtV_inv), tr_(V))               # projector onto ker G*
        Gp = self.Gp = add(inv(add(G, Pi)), Pi, -1)     # pseudo-inverse
        assert is_zero(add(mul(mul(G, Gp), G), G, -1)) and is_zero(mul(Gp, Pi))
        self.ell = ell
        ok, _ = psd_rank(add(G, scal(ell, add(eye(N), Pi, -1)), -1))
        assert ok, "ell is not a lower bound for the positive eigenvalues of G*"
        # S = S_plus - S_minus with rational positive semidefinite parts
        Sf = np.array([[float(x) for x in row] for row in S])
        w, U = np.linalg.eigh(Sf)
        Sm = sum(-w[k] * np.outer(U[:, k], U[:, k]) for k in range(r) if w[k] < 0) + 2.0 ** -20 * np.eye(r)
        den = 1 << 24
        Sm = [[Fr(int(round(Sm[i][j] * den)), den) for j in range(r)] for i in range(r)]
        Sm = [[(Sm[i][j] + Sm[j][i]) / 2 for j in range(r)] for i in range(r)]
        Sp = add(S, Sm)
        assert psd_rank(Sm)[0] and psd_rank(Sp)[0], "splitting of S failed"
        self.Sm, self.Sp = Sm, Sp
        self.pairs = list(itertools.combinations(range(N), 2))
        # matrices of the forms T_plus, T_minus:  T(delta) = tr(S V^T D G+ D V)
        self.Tp, self.Tm = self._form(Sp), self._form(Sm)
        if verbose:
            print(f"{name}: N = {N}, E* = {self.E}, rank G* = 4, M G* = 0 (critical), ker G* of dimension {r}, "
                  f"eigenvalues of S about {np.round(w, 5)}, ell = {ell}")

    def _form(self, S):
        N, V, Gp = self.N, self.V, self.Gp
        Y = []
        for (i, j) in self.pairs:                        # Y_p = E_p V, E_p the symmetric unit matrix of the pair p
            Yp = [[Fr(0)] * self.r for _ in range(N)]
            Yp[i] = list(V[j])
            Yp[j] = list(V[i])
            Y.append(Yp)
        GY = [mul(Gp, y) for y in Y]
        P = len(self.pairs)
        T = [[Fr(0)] * P for _ in range(P)]
        for a in range(P):
            Ya_t = tr_(Y[a])
            for b in range(a, P):
                Z = mul(Ya_t, GY[b])                     # r x r:  Y_a^T G+ Y_b
                val = sum(S[i][j] * Z[j][i] for i in range(self.r) for j in range(self.r))
                Zt = mul(tr_(Y[b]), GY[a])
                val2 = sum(S[i][j] * Zt[j][i] for i in range(self.r) for j in range(self.r))
                T[a][b] = T[b][a] = (val + val2) / 2
        return T

    def phi(self, tau, nu=None):
        """The form Phi for the hypotheses |delta_ij| <= tau (all pairs) and spectral norm of D <= nu.
        Default nu = (N-1) tau (row sums).  If sum_{i<j} delta_ij^2 <= sigma^2 one can take tau = sigma, nu = 3 sigma / 2,
        because the spectral norm is at most the Frobenius norm sqrt(2) sigma."""
        N, G = self.N, self.G
        if nu is None:
            nu = (N - 1) * tau
        rho = nu / self.ell
        if rho >= 1:
            return None, rho
        P = len(self.pairs)
        Phi = [[self.Tp[a][b] / (2 * (1 + rho)) - self.Tm[a][b] / (2 * (1 - rho)) for b in range(P)] for a in range(P)]
        for a, (i, j) in enumerate(self.pairs):
            Phi[a][a] += f2(max(G[i][j] - tau, Fr(-1))) / 2
        return Phi, rho

    def check(self, tau, nu=None, verbose=True):
        Phi, rho = self.phi(tau, nu)
        if Phi is None:
            return False, None
        if not is_pd(Phi):
            return False, None
        ev = np.linalg.eigvalsh(np.array([[float(x) for x in row] for row in Phi]))
        mu = Fr(int(ev[0] * 0.9 * 2 ** 20), 2 ** 20)
        ok = mu > 0 and psd_rank(add(Phi, scal(mu, eye(len(Phi))), -1))[0]
        if verbose:
            print(f"   tau = {tau} ({float(tau):.4f}), nu = {nu if nu is not None else (self.N - 1) * tau}: rho <= {float(rho):.4f}; "
                  f"Phi positive definite (exact); Phi - mu I >= 0 with mu = {mu} = {float(mu):.5f}: {'verified' if ok else 'failed'}")
        return ok, mu

    def check_sum(self, sigma, verbose=True):
        """Hypothesis sum_{i<j} delta_ij^2 <= sigma^2:  tau = sigma, nu = 3 sigma / 2 >= sqrt(2) sigma."""
        return self.check(sigma, Fr(3, 2) * sigma, verbose)


ELL = {"A6": Fr(4, 3), "B6": Fr(3, 2), "C7": Fr(3, 2)}       # the least positive eigenvalue of G*


if __name__ == "__main__":
    name = sys.argv[1]
    L = Local(name, ell=ELL[name])
    if len(sys.argv) > 3 and sys.argv[2] == "sum":           # local3.py NAME sum SIGMA
        ok, mu = L.check_sum(Fr(sys.argv[3]))
        print("RESULT", name, "sum of squares <= sigma^2, sigma =", sys.argv[3], "verified" if ok else "NOT verified")
    elif len(sys.argv) > 2:
        ok, mu = L.check(Fr(sys.argv[2]))
        print("RESULT", name, "tau", sys.argv[2], "verified" if ok else "NOT verified")
    else:
        for label, fn in (("|delta_ij| <= tau", lambda t: L.check(t, verbose=False)),
                          ("sum delta_ij^2 <= sigma^2", lambda t: L.check_sum(t, verbose=False))):
            best = None
            for k in range(1, 120):
                tau = Fr(k, 200)
                ok, mu = fn(tau)
                if not ok:
                    break
                best = (tau, mu)
            print(f"   hypothesis {label}: largest value of the grid k/200 with a verified theorem: {best[0]} ({float(best[0]):.3f}), mu = {float(best[1]):.5f}")
