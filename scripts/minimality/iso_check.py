"""Check that the unique R2 failure found by search_minN.py (N<=24) is isomorphic to G_24 (as complexes)."""
import networkx as nx
def cx_graph(edges, tris):
    # face-incidence graph (Hasse diagram) with dimension labels: complexes isomorphic <=> labelled graphs isomorphic
    H = nx.Graph()
    faces = {(v,) for e in edges for v in e} | {tuple(sorted(e)) for e in edges} | {tuple(sorted(t)) for t in tris}
    for f in faces:
        H.add_node(f, d=len(f))
        for g in faces:
            if len(g) == len(f) - 1 and set(g) <= set(f):
                H.add_edge(f, g)
    return H
hit = cx_graph([(0,1),(0,4),(1,2),(1,4),(2,3),(2,7),(3,7),(3,8),(4,5),(5,6),(5,8),(6,8)], [(0,1,4),(2,3,7),(5,6,8)])
g24 = cx_graph([(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8),(0,4),(3,7),(1,6)], [(0,1,2),(3,4,5),(6,7,8)])
print("search hit isomorphic to G_24:", nx.is_isomorphic(hit, g24, node_match=lambda a, b: a['d'] == b['d']))
