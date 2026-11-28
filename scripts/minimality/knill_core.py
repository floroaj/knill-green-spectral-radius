"""Independent core library for Knill connection matrices (audit, written from scratch).

Conventions (checked against arXiv:2601.18071v2, Sec. 1, 2, 8):
  * G = set of NON-EMPTY faces of a finite abstract simplicial complex
    (Knill's Mathematica `Generate` does Delete[...,1] which removes {}).
  * L(x,y) = 1 iff x ∩ y != ∅ (so L(x,x) = 1).
  * g = L^{-1};  Knill's Green-star formula g(x,y) = w(x) w(y) chi(U(x) ∩ U(y)),
    U(x) = {z in G : x ⊆ z}, w(x) = (-1)^dim x, chi(A) = sum_{z in A} w(z).
"""
from itertools import combinations
import sympy as sp


def closure(facets):
    """All non-empty subsets of the facets, sorted by (dim, lex)."""
    faces = set()
    for f in facets:
        f = tuple(sorted(f))
        for k in range(1, len(f) + 1):
            for c in combinations(f, k):
                faces.add(c)
    return sorted(faces, key=lambda s: (len(s), s))


def connection_matrix(G):
    n = len(G)
    S = [set(x) for x in G]
    return sp.Matrix(n, n, lambda i, j: 1 if S[i] & S[j] else 0)


def omega(x):
    return (-1) ** (len(x) - 1)


def green_star(G):
    """Knill's explicit inverse g(x,y) = w(x) w(y) chi(U(x) ∩ U(y))."""
    n = len(G)
    S = [frozenset(x) for x in G]
    def g(i, j):
        tot = 0
        for z in S:
            if S[i] <= z and S[j] <= z:
                tot += (-1) ** (len(z) - 1)
        return omega(G[i]) * omega(G[j]) * tot
    return sp.Matrix(n, n, g)


def one_skeleton(G):
    V = sorted({v for x in G for v in x})
    E = [x for x in G if len(x) == 2]
    return V, E


def is_flag(G):
    """True iff G equals the Whitney (clique) complex of its 1-skeleton."""
    import networkx as nx
    V, E = one_skeleton(G)
    H = nx.Graph(); H.add_nodes_from(V); H.add_edges_from(E)
    cliques = set()
    for c in nx.enumerate_all_cliques(H):
        cliques.add(tuple(sorted(c)))
    return cliques == set(G)


def is_connected_complex(G):
    import networkx as nx
    V, E = one_skeleton(G)
    H = nx.Graph(); H.add_nodes_from(V); H.add_edges_from(E)
    return nx.is_connected(H)


def support_strongly_connected(M):
    """Support digraph of M (edge i->j iff M[i,j] != 0) strongly connected <=> M irreducible."""
    import networkx as nx
    n = M.shape[0]
    D = nx.DiGraph(); D.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if M[i, j] != 0:
                D.add_edge(i, j)
    return nx.is_strongly_connected(D)
