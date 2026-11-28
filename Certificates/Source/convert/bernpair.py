"""Reference of the checker `CAP/Subdivision/PairKernel.lean`: the sign of a polynomial `h` on the part of a box
where a second polynomial `g` is nonnegative, by subdivision in the Bernstein form.

Every function with a Lean counterpart computes the same natural numbers, step by step. The arrays, the
substitutions `half`, `halfR` and the test `geTest` are those of `certgen/bernstein.py` (`CAP/Subdivision/BernKernel.lean`).

Two arrays are carried through the tree: `xh` for `h` and `xg` for `-g`, each with its own offset (`Ah`, `Ag`
times the binomial array `J`). The weighted sum of an array at a point of the box, minus the offset, is a lower
bound for a positive multiple of the polynomial. A leaf is

* `("leaf", M)`: the entries satisfy `2^rho * xh + M * xg >= (2^rho * Ah + M * Ag) * J`; then
  `2^rho * h - M * g >= 0` in the units of the arrays, hence `h >= 0` where `g >= 0`;
* `("out",)`: the entries satisfy `xg >= (Ag + 1) * J`; then `g < 0` on the box.

The arrays of the root are computed by `root` of the Bernstein checker with a wide slot (the data are exact),
divided by a power of two, rounded down, and moved to narrow slots (`narrow`).
"""
from certgen import bernstein as B
from certgen.packed import mask, ones, monus


class Params:
    """Parameters of the tree: `n` degree, `V` slot width, `Ah`, `Ag` offsets, `rho` the scale of a multiplier."""

    def __init__(self, n, V, Ah, Ag, rho):
        self.n, self.V, self.Ah, self.Ag, self.rho = n, V, Ah, Ag, rho


def narrow_lvl(V, Vt, s, inner, X, cnt):
    acc = 0
    for k in range(cnt):
        acc = acc + (inner((X >> (V * s * k)) & mask(V * s)) << (Vt * s * k))
    return acc


def narrow(V, Vt, r, n, X):
    """Every entry of the array `X` with slots of width `V` is divided by `2^r`, rounded down, reduced modulo `2^Vt`
    and written to a slot of width `Vt`."""
    m = n + 1
    lvl0 = lambda X0: (X0 >> r) & mask(Vt)
    lvl1 = lambda X1: narrow_lvl(V, Vt, 1, lvl0, X1, m)
    lvl2 = lambda X2: narrow_lvl(V, Vt, m, lvl1, X2, m)
    return narrow_lvl(V, Vt, m * m, lvl2, X, m)


def fits2(P, M):
    """The entries of both sides of the test of a leaf with the multiplier `M` are below `2^(V - 1)`."""
    return ((2 * ((P.Ah << P.rho) + M * P.Ag) + 1) << (3 * P.n)) < (1 << monus(P.V, 1))


def leaf_ok(P, J, M, xh, xg):
    N = (P.n + 1) ** 3
    return fits2(P, M) and B.ge_test(P.V, N, (xh << P.rho) + M * xg, ((P.Ah << P.rho) + M * P.Ag) * J)


def out_ok(P, J, xg):
    return B.ge_test(P.V, (P.n + 1) ** 3, xg, (P.Ag + 1) * J)


class _BP:
    def __init__(self, n, V):
        self.n, self.V = n, V


def child(P, G, a, side, X):
    return B.child(_BP(P.n, P.V), G, a, side, X)


def tree_ok(P, G, J, T, xh, xg):
    stack = [(T, xh, xg)]
    while stack:
        T, xh, xg = stack.pop()
        if T[0] == "leaf":
            if not leaf_ok(P, J, T[1], xh, xg):
                return False
        elif T[0] == "out":
            if not out_ok(P, J, xg):
                return False
        else:
            a = T[1]
            stack.append((T[3], child(P, G, a, 1, xh), child(P, G, a, 1, xg)))
            stack.append((T[2], child(P, G, a, 0, xh), child(P, G, a, 0, xg)))
    return True


def pre_ok(P):
    """The conditions on the parameters of the tree: the entries `2 A J` of both arrays are below `2^(V - 1)`."""
    return (1 <= P.V and P.n <= P.V and ((2 * P.Ah + 1) << (3 * P.n)) < (1 << monus(P.V, 1))
            and ((2 * P.Ag + 1) << (3 * P.n)) < (1 << monus(P.V, 1)))


def part_ok(P, path, T, xh, xg):
    """A part of a divided tree: the arrays of its root are computed from the arrays of the root along `path`."""
    G = B.geom(P.n, P.V)
    J = B.binom(P.n, P.V)
    for a, side in path:
        xh, xg = child(P, G, a, side, xh), child(P, G, a, side, xg)
    return tree_ok(P, G, J, T, xh, xg)


# ---------------------------------------------------------------------------------------------
# Generator side
# ---------------------------------------------------------------------------------------------

def unpack_all(V, X, N):
    w = V // 8
    b = X.to_bytes(w * N, "little")
    return [int.from_bytes(b[w * e:w * (e + 1)], "little") for e in range(N)]


def search(P, xh, xg, max_depth=60, max_M_bits=40, log=None):
    """A tree for the arrays `xh`, `xg` of the root, by bisection; `None` if the depth does not suffice. A split is in
    the coordinate in which the first differences of the normalized entries of `xh` are largest."""
    import numpy as np
    n = P.n
    m = n + 1
    N = m ** 3
    G = B.geom(n, P.V)
    J = B.binom(n, P.V)
    Js = unpack_all(P.V, J, N)
    Jf = np.array([float(j) for j in Js]).reshape(m, m, m)          # index [e3][e2][e1]
    AhJ = [P.Ah * j for j in Js]
    AgJ = [P.Ag * j for j in Js]
    stats = dict(nodes=0, leaves=0, out=0, maxdepth=0, maxMbits=0)
    one = 1 << P.rho

    def rec(xh, xg, d):
        stats["nodes"] += 1
        stats["maxdepth"] = max(stats["maxdepth"], d)
        if out_ok(P, J, xg):
            stats["out"] += 1
            return ("out",)
        hs = [x - a for x, a in zip(unpack_all(P.V, xh, N), AhJ)]
        gs = [x - a for x, a in zip(unpack_all(P.V, xg, N), AgJ)]
        lo, hi, ok = 0, None, True
        for h, g in zip(hs, gs):
            if g > 0:
                if h < 0:
                    lo = max(lo, -((h * one) // g))            # ceil(-h 2^rho / g)
            elif g < 0:
                if h < 0:
                    ok = False
                    break
                b = (h * one) // (-g)
                hi = b if hi is None else min(hi, b)
            elif h < 0:
                ok = False
                break
        if ok and (hi is None or lo <= hi) and lo.bit_length() <= max_M_bits:
            M = lo
            if leaf_ok(P, J, M, xh, xg):
                stats["leaves"] += 1
                stats["maxMbits"] = max(stats["maxMbits"], M.bit_length())
                return ("leaf", M)
        if d == max_depth:
            return None
        b = np.array([float(h) for h in hs]).reshape(m, m, m) / Jf
        var = [float(np.abs(np.diff(b, axis=2 - a)).max()) for a in range(3)]
        a = int(np.argmax(var))
        lt = rec(child(P, G, a, 0, xh), child(P, G, a, 0, xg), d + 1)
        if lt is None:
            return None
        rt = rec(child(P, G, a, 1, xh), child(P, G, a, 1, xg), d + 1)
        return None if rt is None else ("split", a, lt, rt)

    T = rec(xh, xg, 0)
    if log:
        log(f"    search: {stats}")
    return T, stats


def splits(T):
    return 1 + splits(T[2]) + splits(T[3]) if T[0] == "split" else 0


def depth(T):
    return 1 + max(depth(T[2]), depth(T[3])) if T[0] == "split" else 0


def cut(T, max_splits):
    """Divide a tree: `(top, parts)`. The leaves `("part", i)` of `top` name the parts; `parts[i] = (path, subtree)`
    with at most `max_splits` splits in a subtree, unless a subtree is a single split."""
    parts = []

    def rec(T, path):
        if T[0] != "split" or splits(T) <= max_splits:
            parts.append((tuple(path), T))
            return ("part", len(parts) - 1)
        return ("split", T[1], rec(T[2], path + [(T[1], 0)]), rec(T[3], path + [(T[1], 1)]))

    return rec(T, []), parts


def lean_tree(T):
    """The tree as a Lean term of type `CAP.BernPair.Tree`."""
    if T[0] == "leaf":
        return f"(.leaf {T[1]})"
    if T[0] == "out":
        return ".out"
    return f"(.split {T[1]} {lean_tree(T[2])} {lean_tree(T[3])})"
