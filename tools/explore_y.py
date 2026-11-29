"""
explore_y.py — Explores the multigraphs of the list Y: Betti numbers, homologically trivial simple cycles of length 8
or 16 in the universal abelian covering, and the worst smallest 2^k-cycle in random abelian coverings.
"""

from __future__ import annotations
from collections import defaultdict
from typing import Dict, List, Tuple


def make_Y_multigraphs():
    """Construye los 12 multigrafos de Y como listas de aristas etiquetadas (u, v, eid)."""
    graphs = {}

    def from_cayley_abelian(name, invs, S_bar):
        import itertools
        elems = list(itertools.product(*(range(d) for d in invs)))
        idx = {e: i for i, e in enumerate(elems)}
        n = len(elems)
        r = len(invs)
        def add(u, v): return idx[tuple((elems[u][k] + elems[v][k]) % invs[k] for k in range(r))]
        def neg(u): return idx[tuple((-elems[u][k]) % invs[k] for k in range(r))]
        # Emparejar aristas no dirigidas correctamente (si s = -s, emparejar g con g+s; si s != -s, cada par {s,-s} da 1 arista no dirigida por par {g, g+s})
        edges = []  # lista de (u, v) no dirigidas
        used_gen_idx = set()
        S_idx = [idx[s] for s in S_bar]
        for gi, s in enumerate(S_idx):
            if gi in used_gen_idx:
                continue
            if neg(s) == s:
                # involución en H_bar: si aparece multiplicidad m, cada copia da un emparejamiento perfecto
                used_gen_idx.add(gi)
                for u in range(n):
                    v = add(u, s)
                    if u < v:
                        edges.append((u, v))
            else:
                # buscar su inverso no usado
                gj = next(j for j in range(gi + 1, len(S_idx)) if j not in used_gen_idx and S_idx[j] == neg(s))
                used_gen_idx.add(gi)
                used_gen_idx.add(gj)
                for u in range(n):
                    v = add(u, s)
                    edges.append((u, v))
        # Construir lista de adyacencia con (vecino, eid, dir in {+1, -1})
        adj = [[] for _ in range(n)]
        for eid, (u, v) in enumerate(edges):
            adj[u].append((v, eid, 1))
            adj[v].append((u, eid, -1))
        graphs[name] = (n, edges, adj)

    from_cayley_abelian("1. theta_3",   (2,),        [(1,), (1,), (1,)])
    from_cayley_abelian("2. K4",        (2, 2),      [(0, 1), (1, 0), (1, 1)])
    from_cayley_abelian("3. C4_(2,1)",  (2, 2),      [(0, 1), (0, 1), (1, 0)])
    from_cayley_abelian("4. M4_dbl",    (4,),        [(1,), (3,), (2,), (2,)])
    from_cayley_abelian("5. K5",        (5,),        [(1,), (4,), (2,), (3,)])
    from_cayley_abelian("6. P3",        (6,),        [(2,), (4,), (3,)])
    from_cayley_abelian("7. K3,3 (M6)", (6,),        [(1,), (5,), (3,)])
    from_cayley_abelian("8. K2,2,2",    (6,),        [(1,), (5,), (2,), (4,)])
    from_cayley_abelian("9. M8",        (8,),        [(1,), (7,), (4,)])
    from_cayley_abelian("10. Q3 (P4)",  (2, 2, 2),   [(0, 0, 1), (0, 1, 0), (1, 0, 0)])
    from_cayley_abelian("11. P5",       (10,),       [(2,), (8,), (5,)])
    from_cayley_abelian("12. M10",      (10,),       [(1,), (9,), (5,)])
    return graphs


def find_homological_cycle(n, edges, adj, L, max_nodes=300_000):
    """
    Busca un ciclo simple en el cubrimiento abeliano UNIVERSAL de Y de largo L
    (es decir, caminata cerrada sin backtracking de largo L que atraviesa cada arista
    igual número de veces en cada dirección, y sin repetir estado (vertice, vector_flujos)).
    """
    m = len(edges)
    zero_fl = (0,) * m
    start = (0, zero_fl)
    vis = {start}
    nodes = 0
    found = None
    path_edges = []

    def dfs(u, fl, step, last_eid, last_dir):
        nonlocal nodes, found
        if found is not None or nodes >= max_nodes:
            return
        nodes += 1
        rem = L - step
        # Cota L1 exacta: cada arista con |fl[e]| > 0 requiere al menos |fl[e]| pasos para volver a 0
        l1 = sum(abs(c) for c in fl)
        if l1 > rem:
            return
        if rem == 0:
            if u == 0 and fl == zero_fl:
                found = list(path_edges)
            return
        for v, eid, d in adj[u]:
            if eid == last_eid and d == -last_dir:
                continue  # sin backtracking inmediato
            nfl = fl[:eid] + (fl[eid] + d,) + fl[eid + 1:]
            st = (v, nfl)
            if step + 1 < L:
                if st in vis:
                    continue
                vis.add(st)
                path_edges.append((eid, d))
                dfs(v, nfl, step + 1, eid, d)
                path_edges.pop()
                vis.remove(st)
            else:
                if st == start:
                    path_edges.append((eid, d))
                    found = list(path_edges)
                    path_edges.pop()
                    return

    # Fijar primer paso desde 0
    for v1, eid1, d1 in adj[0]:
        nfl1 = zero_fl[:eid1] + (d1,) + zero_fl[eid1 + 1:]
        st1 = (v1, nfl1)
        vis.add(st1)
        path_edges.append((eid1, d1))
        dfs(v1, nfl1, 1, eid1, d1)
        path_edges.pop()
        vis.remove(st1)
        if found is not None:
            break
    return found, nodes


if __name__ == "__main__":
    graphs = make_Y_multigraphs()
    print("=== Exploración de los 12 multigrafos de Y ===")
    for name, (n, edges, adj) in graphs.items():
        m = len(edges)
        beta = m - n + 1
        c8, nd8 = find_homological_cycle(n, edges, adj, 8, max_nodes=200_000)
        c16, nd16 = find_homological_cycle(n, edges, adj, 16, max_nodes=300_000)
        print(f"  {name:14s}: |V|={n:2d}, |E|={m:2d}, beta={beta} | univ_C8={'SÍ' if c8 else 'No':2s} (nd={nd8:5d}) | univ_C16={'SÍ' if c16 else 'No':2s} (nd={nd16:6d})")
