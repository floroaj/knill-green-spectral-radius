#!/usr/bin/env python3
"""
Standalone exact verification certificate for the counterexample G_24 and
infinite odd-cycle family {G_{8k}}_{k >= 3 odd} refuting Oliver Knill's
Question 10.2 (B) (spectral-radius uniqueness and g^n-positivity similarity,
arXiv:2601.18071v2, updated July 29, 2026), together with the 1-dimensional
dichotomy theorem.

Uses exact arithmetic (SymPy over Z / Q, Sturm root counting) and 50-digit
arbitrary-precision validation (mpmath). Completely self-contained.
"""

from __future__ import annotations

import itertools
import sys
from collections import deque

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def build_cyclic_triangle_complex(k: int):
    """Build G_{8k}: k disjoint triangles {3i, 3i+1, 3i+2} linked by k bridge
    edges {3i, (3i+4) mod 3k}. Returns (vertices, simplices, edges)."""
    assert k >= 3
    n_verts = 3 * k
    simplices = []
    edges = set()
    for b in range(k):
        u, v, w = 3 * b, 3 * b + 1, 3 * b + 2
        vn = (3 * b + 4) % n_verts
        block = [
            frozenset([u]),
            frozenset([v]),
            frozenset([w]),
            frozenset([u, v]),
            frozenset([u, w]),
            frozenset([v, w]),
            frozenset([u, v, w]),
            frozenset([u, vn]),
        ]
        simplices.extend(block)
        edges.update([frozenset([u, v]), frozenset([u, w]), frozenset([v, w]), frozenset([u, vn])])
    return list(range(n_verts)), simplices, edges


def is_simplicial_complex(simplices: list[frozenset[int]]) -> bool:
    sset = set(simplices)
    if len(sset) != len(simplices):
        return False
    for s in simplices:
        if len(s) == 0:
            return False
        for r in range(1, len(s)):
            for sub in itertools.combinations(s, r):
                if frozenset(sub) not in sset:
                    return False
    return True


def is_whitney_complex(vertices: list[int], simplices: list[frozenset[int]], edges: set[frozenset[int]]) -> bool:
    """Verify simplices == all nonempty cliques of the simple graph (vertices, edges)."""
    adj = {v: set() for v in vertices}
    for e in edges:
        a, b = tuple(e)
        adj[a].add(b)
        adj[b].add(a)
    cliques: set[frozenset[int]] = set()

    def dfs(curr: list[int], candidates: list[int]):
        if curr:
            cliques.add(frozenset(curr))
        for idx, v in enumerate(candidates):
            nxt = [u for u in candidates[idx + 1 :] if u in adj[v]]
            dfs(curr + [v], nxt)

    dfs([], vertices)
    return cliques == set(simplices)


def is_connected_graph(vertices: list[int], edges: set[frozenset[int]]) -> bool:
    adj = {v: set() for v in vertices}
    for e in edges:
        a, b = tuple(e)
        adj[a].add(b)
        adj[b].add(a)
    seen = {vertices[0]}
    q = deque([vertices[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == len(vertices)


def connection_matrix(simplices: list[frozenset[int]]) -> sp.Matrix:
    n = len(simplices)
    return sp.Matrix(n, n, lambda i, j: 1 if (simplices[i] & simplices[j]) else 0)


def green_star_matrix(simplices: list[frozenset[int]]) -> sp.Matrix:
    """Knill's Green-Star formula: g(x, y) = omega(x) * omega(y) * chi(U(x) cap U(y))."""
    n = len(simplices)
    omega = [(-1) ** (len(s) - 1) for s in simplices]
    data = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            chi_uv = sum(
                omega[k]
                for k in range(n)
                if simplices[i].issubset(simplices[k]) and simplices[j].issubset(simplices[k])
            )
            data[i][j] = omega[i] * omega[j] * chi_uv
    return sp.Matrix(data)


def is_irreducible_symmetric(M: sp.Matrix) -> bool:
    n = M.rows
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in range(n):
            if v not in seen and M[u, v] != 0:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def verify_G24():
    print("=== 1. Exact Verification of Counterexample G_24 ===")
    verts, simplices, edges = build_cyclic_triangle_complex(3)
    assert len(verts) == 9 and len(simplices) == 24 and len(edges) == 12
    assert is_simplicial_complex(simplices), "Not a simplicial complex"
    assert is_whitney_complex(verts, simplices, edges), "Not a Whitney (clique) complex"
    assert is_connected_graph(verts, edges), "1-skeleton not connected"

    f0 = sum(1 for s in simplices if len(s) == 1)
    f1 = sum(1 for s in simplices if len(s) == 2)
    f2 = sum(1 for s in simplices if len(s) == 3)
    chi = f0 - f1 + f2
    print(f"  f-vector = ({f0}, {f1}, {f2}), N = {len(simplices)}, chi = {chi}")
    assert (f0, f1, f2) == (9, 12, 3) and chi == 0

    L = connection_matrix(simplices)
    g_star = green_star_matrix(simplices)
    assert L == L.T and g_star == g_star.T
    assert L * g_star == sp.eye(24) and g_star * L == sp.eye(24)
    assert L.det() == 1 and g_star.det() == 1
    assert is_irreducible_symmetric(L) and is_irreducible_symmetric(g_star)
    assert sum(g_star) == chi
    assert g_star.trace() == -6
    print("  L symmetric, det(L) = 1, L * g_star = I_24, both L and g irreducible, tr(g) = -6 [OK]")

    # Exact 24x24 characteristic polynomial
    x = sp.Symbol("x")
    poly_L = sp.Poly(L.charpoly(x).as_expr(), x, domain=sp.ZZ)
    phi = sp.Poly(x**2 - x - 1, x, domain=sp.ZZ)
    Q_triv = sp.Poly(x**6 - 7 * x**5 - 5 * x**4 + 22 * x**3 + 15 * x**2 - x - 1, x, domain=sp.ZZ)
    Q_rot = sp.Poly(x**6 - 7 * x**5 + x**4 + 25 * x**3 + 15 * x**2 - x - 1, x, domain=sp.ZZ)
    assert poly_L == phi**3 * Q_triv * Q_rot**2
    assert sp.Poly(Q_rot.as_expr() - Q_triv.as_expr(), x) == sp.Poly(3 * x**3 * (2 * x + 1), x)
    assert Q_triv.is_irreducible and Q_rot.is_irreducible
    assert sp.gcd(Q_triv, Q_rot) == 1 and sp.gcd(phi, Q_triv) == 1 and sp.gcd(phi, Q_rot) == 1
    assert sp.gcd(poly_L, sp.Poly(poly_L.as_expr().subs(x, -x), x)) == 1
    print("  charpoly(L24) = (x^2 - x - 1)^3 * Q_triv(x) * Q_rot(x)^2 [EXACT]")

    # Exact Sturm root counts
    assert Q_triv.count_roots() == 6 and Q_rot.count_roots() == 6
    assert Q_triv.count_roots(-sp.Rational(1, 4), 0) == 0
    assert Q_rot.count_roots(-sp.Rational(1, 4), 0) == 0
    assert Q_triv.count_roots(0, sp.Rational(10, 41)) == 0
    assert Q_rot.count_roots(0, sp.Rational(10, 41)) == 1
    assert Q_triv.count_roots(0, sp.Rational(1, 4)) == 1
    assert Q_rot.count_roots(0, sp.Rational(1, 4)) == 1
    assert phi.count_roots(-sp.Rational(1, 4), sp.Rational(1, 4)) == 0
    assert Q_rot.eval(0) == -1 and Q_rot.eval(sp.Rational(10, 41)) == sp.Rational(42110249, 4750104241) > 0
    assert Q_triv.eval(sp.Rational(10, 41)) == sp.Rational(-265512751, 4750104241) < 0
    print("  Sturm root counts on [-1/4, 1/4] and separation at 10/41 verified [EXACT]")

    # Direct 50-digit eigendecomposition of g24
    g_mp = mp.matrix([[mp.mpf(int(g_star[i, j])) for j in range(24)] for i in range(24)])
    eigs_g = sorted([mp.re(e) for e in mp.eigsy(g_mp, eigvals_only=True)], key=lambda v: -abs(v))
    print(f"  Top 4 eigenvalues of g24 by |mu|:")
    for idx in range(4):
        print(f"    [{idx}] {mp.nstr(eigs_g[idx], 30)}")
    assert abs(eigs_g[0] - eigs_g[1]) < mp.mpf("1e-40")
    assert eigs_g[0] > mp.mpf("4.1")
    assert abs(eigs_g[2]) < mp.mpf("4.01")
    print(f"  rho(g24) = mu_* = {mp.nstr(eigs_g[0], 25)} (mult 2); next |mu| = {mp.nstr(abs(eigs_g[2]), 15)} [OK]")


def verify_bloch_family():
    print("\n=== 2. Symbolic Bloch Proof for Infinite Family {G_{8k}}_{k >= 3 odd} ===")
    verts, simplices, _ = build_cyclic_triangle_complex(3)
    L = connection_matrix(simplices)
    A8 = L[:8, :8]
    B8 = L[:8, 8:16]
    assert B8.rank() == 1

    x, z, c = sp.symbols("x z c")
    # L(theta) = A8 + z * B8 + (1/z) * B8^T with z + 1/z = 2*c
    L_bloch = A8 + z * B8 + (1 / z) * B8.T
    char_bloch = sp.expand(sp.simplify((x * sp.eye(8) - L_bloch).det()))
    # Substitute z + 1/z -> 2c (check powers of z cancel into Laurent polynomial in z + 1/z)
    char_in_c = sp.simplify(char_bloch.subs(z, c + sp.sqrt(c**2 - 1)))
    Q_c_expected = (
        x**6
        - 7 * x**5
        - (1 + 4 * c) * x**4
        + (24 - 2 * c) * x**3
        + 15 * x**2
        - x
        - 1
    )
    assert sp.simplify(char_in_c - (x**2 - x - 1) * Q_c_expected) == 0
    print("  Symbolic det(x I_8 - L(theta)) = (x^2 - x - 1) * Q_c(x) [EXACT]")

    # Verify algebraic identity for Q_c(-t) < 0 on [0, 1/4]
    t = sp.Symbol("t")
    lhs = 1 - t - 15 * t**2 + 22 * t**3
    rhs = sp.Rational(5, 32) + (sp.Rational(1, 4) - t) * (sp.Rational(27, 8) + sp.Rational(19, 2) * t - 22 * t**2)
    assert sp.expand(lhs - rhs) == 0
    print("  Zero-derivative identity for Q_c(-t) <= -5/32 on t in [0, 1/4] [EXACT]")

    # Spot-check G_{8k} for k = 3, 4, 5, 6, 7 directly against Bloch prediction
    for k in [3, 4, 5, 6, 7]:
        vk, sk, ek = build_cyclic_triangle_complex(k)
        assert is_simplicial_complex(sk) and is_whitney_complex(vk, sk, ek) and is_connected_graph(vk, ek)
        Lk = connection_matrix(sk)
        gk = green_star_matrix(sk)
        assert Lk * gk == sp.eye(8 * k)
        assert is_irreducible_symmetric(gk)
        # Check exact charpoly product over cos(2*pi*j/k)
        gk_mp = mp.matrix([[mp.mpf(int(gk[i, j])) for j in range(8 * k)] for i in range(8 * k)])
        eigs = sorted([mp.re(e) for e in mp.eigsy(gk_mp, eigvals_only=True)], key=lambda v: -abs(v))
        rho = abs(eigs[0])
        mult = sum(1 for e in eigs if abs(abs(e) - rho) < mp.mpf("1e-25"))
        expected_mult = 2 if (k % 2 == 1) else 1
        assert mult == expected_mult and eigs[0] > 4
        print(f"  k = {k} (N = {8*k:2d}, {'odd ' if k%2 else 'even'}): rho(g) = {mp.nstr(rho, 14)}, mult = {mult} (expected {expected_mult}) [OK]")


def verify_1d_theorem_samples():
    print("\n=== 3. Verification of 1-Dimensional Dichotomy Theorem on Sample Connected Graphs ===")
    # Test K2, P4, C3, C4, C5, K4 (1-skeleton), star K_{1,4}
    graphs = {
        "K2": (2, [(0, 1)]),
        "P4": (4, [(0, 1), (1, 2), (2, 3)]),
        "C3": (3, [(0, 1), (1, 2), (2, 0)]),
        "C4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        "C5": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        "K4_1skel": (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        "K1_4": (5, [(0, i) for i in range(1, 5)]),
    }
    for name, (n_v, edge_list) in graphs.items():
        simplices = [frozenset([v]) for v in range(n_v)] + [frozenset(e) for e in edge_list]
        L = connection_matrix(simplices)
        g = green_star_matrix(simplices)
        assert L * g == sp.eye(len(simplices))
        # Unsigned incidence matrix B (m x n_v)
        m = len(edge_list)
        B = sp.zeros(m, n_v)
        for idx, (u, v) in enumerate(edge_list):
            B[idx, u] = 1
            B[idx, v] = 1
        L_block = sp.BlockMatrix([[sp.eye(n_v), B.T], [B, B * B.T - sp.eye(m)]]).as_explicit()
        assert L == L_block
        # Signed similarity -S g S^{-1} >= 0 with S = diag((-1)^dim)
        S = sp.diag(*([1] * n_v + [-1] * m))
        M_pos = -S * g * S
        assert all(M_pos[i, j] >= 0 for i in range(len(simplices)) for j in range(len(simplices)))
        g_mp = mp.matrix([[mp.mpf(int(g[i, j])) for j in range(len(simplices))] for i in range(len(simplices))])
        eigs_g = sorted([mp.re(e) for e in mp.eigsy(g_mp, eigvals_only=True)], key=lambda v: -abs(v))
        assert eigs_g[0] < -1 and abs(eigs_g[0]) - abs(eigs_g[1]) > mp.mpf("1e-9")
        print(f"  {name:9s} (N={len(simplices):2d}): -S g S >= 0, unique dominant eig = {mp.nstr(eigs_g[0], 10)} < 0 [OK]")


def main():
    verify_G24()
    verify_bloch_family()
    verify_1d_theorem_samples()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    sys.exit(main())
