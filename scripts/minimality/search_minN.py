"""Exhaustive floating-point search for the reading R2 ('the eigenvalue of g of maximal modulus is simple')
over ALL connected finite abstract simplicial complexes G (flag or not) with dim G >= 2 and
|G| = N <= NMAX.  (dim 1 is excluded because R2 is PROVED for every connected 1-dim complex,
see Theorem 1.3 of the paper.)  4-simplices are impossible for N <= 30 (a 4-simplex closure has 31 faces).
The test is numerical: a complex is reported when the two largest eigenvalue moduli of g agree
to relative precision 1e-9 (this also catches a tie between +rho and -rho).

Graph generation: connected graphs on v <= 7 vertices from the networkx atlas; v = 8..11 by
adding a vertex adjacent to a non-empty subset (every connected graph has a non-cut vertex),
deduplicated by WL-hash buckets + exact isomorphism test.
Complexes: 1-skeleton = the graph; any non-empty subset T of its 3-cliques; any subset of the
4-cliques whose four triangles lie in T.  Budget v + e + |T| + |tets| <= NMAX.
"""
import sys, time
from itertools import combinations
import numpy as np
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 23

def emax(v):  # need at least one triangle
    return NMAX - v - 1

def dedup(graphs):
    buckets = {}
    out = []
    for H in graphs:
        h = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        lst = buckets.setdefault(h, [])
        if any(nx.is_isomorphic(H, K) for K in lst):
            continue
        lst.append(H); out.append(H)
    return out

levels = {}
atlas = [H for H in graph_atlas_g()[1:] if nx.is_connected(H)]
for v in range(3, 8):
    levels[v] = [H for H in atlas if H.number_of_nodes() == v and H.number_of_edges() <= emax(v)]
v = 8
while emax(v) >= v:  # a connected graph containing a triangle has e >= v
    cand = []
    for H in levels[v - 1]:
        e = H.number_of_edges()
        for d in range(1, emax(v) - e + 1):
            for S in combinations(range(v - 1), d):
                K = H.copy(); K.add_node(v - 1); K.add_edges_from((v - 1, s) for s in S)
                cand.append(K)
    levels[v] = dedup(cand)
    v += 1
# keep only graphs containing a triangle
for v in levels:
    levels[v] = [H for H in levels[v] if any(True for c in nx.enumerate_all_cliques(H) if len(c) == 3)]
print("NMAX =", NMAX, " graphs with a triangle per #vertices:", {v: len(levels[v]) for v in sorted(levels)}, flush=True)

def analyse(faces):
    S = [set(s) for s in faces]
    n = len(faces)
    L = np.array([[1.0 if S[i] & S[j] else 0.0 for j in range(n)] for i in range(n)])
    ev = np.linalg.eigvalsh(np.linalg.inv(L))
    a = np.sort(np.abs(ev))[::-1]
    return a[0], a[1], ev

t0 = time.time()
ncx = 0; fails = []; closest = (9e9, None)
for v in sorted(levels):
    for H in levels[v]:
        V = [(u,) for u in sorted(H.nodes())]
        E = [tuple(sorted(e)) for e in H.edges()]
        tris = [tuple(sorted(c)) for c in nx.enumerate_all_cliques(H) if len(c) == 3]
        tets_all = [tuple(sorted(c)) for c in nx.enumerate_all_cliques(H) if len(c) == 4]
        budget = NMAX - v - len(E)
        for t in range(1, min(budget, len(tris)) + 1):
            for T in combinations(tris, t):
                Tset = set(T)
                tets_ok = [q for q in tets_all if all(f in Tset for f in combinations(q, 3))]
                for s in range(0, min(budget - t, len(tets_ok)) + 1):
                    for Q in combinations(tets_ok, s):
                        faces = V + E + list(T) + list(Q)
                        r1, r2, ev = analyse(faces)
                        ncx += 1
                        rel = (r1 - r2) / r1
                        if rel < 1e-9:
                            fails.append((len(faces), sorted(E), T, Q))
                        elif rel < closest[0]:
                            closest = (rel, (len(faces), sorted(E), T, Q))
print(f"complexes tested: {ncx}  time {time.time() - t0:.1f}s", flush=True)
print("R2 failures (rho(g) attained twice, with multiplicity):", len(fails))
for f in sorted(fails)[:20]:
    print("  ", f)
print("closest non-failure: relative gap (|mu1|-|mu2|)/|mu1| =", closest[0], closest[1])
