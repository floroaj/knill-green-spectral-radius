"""Sanity check of the graph generator used in search_minN.py: count connected graphs by (v, e)
and compare with OEIS A054924 (connected graphs on n nodes with k edges)."""
from itertools import combinations
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
import warnings; warnings.filterwarnings("ignore")

NMAX = 24
emax = lambda v: NMAX - v - 1
def dedup(graphs):
    buckets, out = {}, []
    for H in graphs:
        h = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        lst = buckets.setdefault(h, [])
        if any(nx.is_isomorphic(H, K) for K in lst):
            continue
        lst.append(H); out.append(H)
    return out
atlas = [H for H in graph_atlas_g()[1:] if nx.is_connected(H)]
levels = {7: [H for H in atlas if H.number_of_nodes() == 7 and H.number_of_edges() <= emax(7)]}
for v in (8, 9):
    cand = []
    for H in levels[v - 1]:
        e = H.number_of_edges()
        for d in range(1, emax(v) - e + 1):
            for S in combinations(range(v - 1), d):
                K = H.copy(); K.add_node(v - 1); K.add_edges_from((v - 1, s) for s in S); cand.append(K)
    levels[v] = dedup(cand)
OEIS = {8: [23, 89, 236, 486, 814, 1169, 1454, 1579, 1515], 9: [47, 240, 797, 2075, 4495, 8404, 13855]}
for v in (8, 9):
    cnt = [sum(1 for H in levels[v] if H.number_of_edges() == e) for e in range(v - 1, emax(v) + 1)]
    print(f"v={v}: generated counts by e={v-1}..{emax(v)}: {cnt}")
    print(f"      OEIS A054924 row:              {OEIS[v]}   match={cnt == OEIS[v]}")
