"""
verify_tree_certificates_sympy.py — Verifier 2 of the tree certificates data/cert_Y_*.json, written independently: SymPy, networkx
isomorphism, unimodular basis of H_1(Y; Z) and brute force over the superlattices of full-rank leaves.
"""

from __future__ import annotations
import itertools
import json
import os
import time
from collections import defaultdict
from typing import Any, Dict, List, Sequence, Set, Tuple

import networkx as nx
import sympy as sp

from audit_theorem_q import (
    canon_sign,
    sp_basis_rows,
    sp_in_span,
    sp_is_sublattice,
    to_nx_multigraph,
    verify_homology_basis,
    verify_walk_strict,
)
from explore_y import make_Y_multigraphs


def _reduce_mod_upper_hnf(v: Sequence[int], L_rows: Sequence[Sequence[int]], beta: int) -> Tuple[int, ...]:
    """Reduce v módulo un retículo L de rango completo en HNF triangular superior."""
    rem = list(v)
    for i in range(beta):
        piv = L_rows[i][i]
        q = rem[i] // piv
        if q != 0:
            row = L_rows[i]
            for c in range(i, beta):
                rem[c] -= q * row[c]
    return tuple(rem)


def _check_derived_graph_has_pow2(n: int, edges: Sequence[Sequence[int]], edge_vec: Sequence[Sequence[int]],
                                  beta: int, L_rows: Sequence[Sequence[int]], L_max: int = 32) -> int:
    """Construye el grafo derivado finito Gamma_L y busca por DFS exacto un ciclo simple 2^k <= L_max."""
    # Reducir L_rows a HNF triangular superior propia mediante SymPy? Mejor: usar representantes de Z^beta / L
    # Usando la forma normal de Hermite por filas de lattices_y solo para iterar el grupo finito,
    # o directamente usando SymPy Smith Normal Form: U * L_mat * V = S (diagonal d_0..d_{beta-1})!
    # Con SNF de SymPy (100% independiente de lattices_y):
    #   L = rowspace(L_mat) => v ∈ L <=> v * V está en Z·d_0 × ... × Z·d_{beta-1}!
    #   Así Z^beta / L ≅ Z_{d_0} × ... × Z_{d_{beta-1}} mediante phi(v) = (v * V) mod (d_0..d_{beta-1})!
    from sympy.matrices.normalforms import smith_normal_decomp
    L_mat = sp.Matrix(L_rows)
    S_snf, U_snf, V_snf = smith_normal_decomp(L_mat)
    ds = [int(abs(S_snf[i, i])) for i in range(beta)]
    V_int = [[int(V_snf[i, j]) for j in range(beta)] for i in range(beta)]

    def to_group(v: Sequence[int]) -> Tuple[int, ...]:
        return tuple(sum(v[k] * V_int[k][j] for k in range(beta)) % ds[j] for j in range(beta))

    elems = list(itertools.product(*(range(d) for d in ds)))
    ev_g = [to_group(ev) for ev in edge_vec]
    adj: Dict[Tuple[int, Tuple[int, ...]], List[Tuple[int, Tuple[int, ...]]]] = defaultdict(list)
    for (u, w), gv in zip(edges, ev_g):
        for a in elems:
            b = tuple((a[j] + gv[j]) % ds[j] for j in range(beta))
            adj[(u, a)].append((w, b))
            adj[(w, b)].append((u, a))
    # Comprobar simplicidad del grafo derivado
    for v_node, nbs in adj.items():
        assert len(set(nbs)) == len(nbs), f"Grafo derivado NO simple en hoja full_rank!"

    zero = (0,) * beta
    from collections import deque
    for target_L in (4, 8, 16, 32):
        if target_L > L_max or target_L > len(adj):
            continue
        for v0 in range(n):
            start = (v0, zero)
            dist = {start: 0}
            q = deque([start])
            max_d = target_L // 2
            while q:
                u = q.popleft()
                if dist[u] >= max_d:
                    continue
                for nb in adj[u]:
                    if nb not in dist:
                        dist[nb] = dist[u] + 1
                        q.append(nb)
            vis = {start}
            found = False

            def dfs(u, dep):
                nonlocal found
                if found:
                    return
                rem = target_L - dep
                if rem == 1:
                    if start in adj[u]:
                        found = True
                    return
                for nb in adj[u]:
                    if nb in vis:
                        continue
                    if rem - 1 <= max_d:
                        dn = dist.get(nb)
                        if dn is None or dn > rem - 1:
                            continue
                    vis.add(nb)
                    dfs(nb, dep + 1)
                    vis.remove(nb)
                    if found:
                        return

            for nb in adj[start]:
                vis.add(nb)
                dfs(nb, 1)
                vis.remove(nb)
                if found:
                    return target_L
    raise AssertionError(f"Hoja full_rank sin ciclo <= {L_max}!")


def verify_any_certificate_sympy(path: str, expected_graph_nx: nx.MultiGraph) -> Dict[str, Any]:
    """
    Auditor SymPy 100% independiente para CUALQUIER certificado JSON (con o sin hojas full_rank).
    """
    with open(path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    g = cert["graph"]
    n = g["n"]
    edges = g["edges"]
    beta = g["beta"]
    edge_vec = g["edge_vec"]

    # 1. Isomorfismo exacto de grafos
    G_cert = to_nx_multigraph(n, edges)
    assert nx.is_isomorphic(G_cert, expected_graph_nx), f"Grafo no isomorfo en {path}!"

    # 2. Base unimodular H_1(Y; Z) -> Z^beta
    verify_homology_basis(n, edges, edge_vec, beta)

    # 3. F_simple exacto
    by_pair = defaultdict(list)
    for eid, (u, v) in enumerate(edges):
        by_pair[(min(u, v), max(u, v))].append((eid, 1 if u < v else -1))
    real_F: Set[Tuple[int, ...]] = set()
    for lst in by_pair.values():
        for i in range(len(lst)):
            e1, s1 = lst[i]
            for j in range(i + 1, len(lst)):
                e2, s2 = lst[j]
                diff = [s1 * edge_vec[e1][k] - s2 * edge_vec[e2][k] for k in range(beta)]
                real_F.add(canon_sign(diff))
    F_cert = {canon_sign(v) for v in g["F_simple"]}
    assert F_cert == real_F, f"F_simple discrepa en {path}"

    nodes = {nd["id"]: nd for nd in cert["nodes"]}
    root = nodes[cert["root_id"]]
    assert sp_basis_rows(root["M"], beta) == [], f"Raíz no es {{0}} en {path}"

    state: Dict[int, int] = {}
    stats = {"visited": 0, "branch": 0, "word_leaf": 0, "simplicity": 0, "full_rank": 0, "max_len": 0}

    def check_node(nid: int):
        st = state.get(nid, 0)
        if st == 2:
            return
        assert st == 0, f"¡Ciclo en el DAG en nodo {nid} de {path}!"
        state[nid] = 1
        nd = nodes[nid]
        M = [r for r in nd["M"] if any(c != 0 for c in r)]
        M_basis = sp_basis_rows(M, beta)
        assert len(M_basis) == len(M)
        kind = nd["kind"]
        stats["visited"] += 1

        if kind == "simplicity":
            stats["simplicity"] += 1
            assert any(sp_in_span(fv, M_basis, beta) for fv in real_F), \
                f"Nodo {nid} de {path}: simplicity pero M no interseca F!"

        elif kind == "word_leaf":
            stats["word_leaf"] += 1
            fw, D, _ = verify_walk_strict(g, nd["start_v"], nd["steps"])
            stats["max_len"] = max(stats["max_len"], len(nd["steps"]))
            assert sp_in_span(fw, M_basis, beta)
            for d in D:
                assert not sp_in_span(d, M_basis, beta)
                basis_md = sp_basis_rows(list(M) + [list(d)], beta)
                assert any(sp_in_span(fv, basis_md, beta) for fv in real_F), \
                    f"Nodo {nid} de {path}: d={d} no queda podado por F!"

        elif kind == "branch":
            stats["branch"] += 1
            fw, D, _ = verify_walk_strict(g, nd["start_v"], nd["steps"])
            stats["max_len"] = max(stats["max_len"], len(nd["steps"]))
            assert sp_in_span(fw, M_basis, beta)
            for d in D:
                assert not sp_in_span(d, M_basis, beta)
            child_bases = []
            for br in nd["branches"]:
                cid = br["child_id"]
                assert cid in nodes
                M_ch = [r for r in nodes[cid]["M"] if any(c != 0 for c in r)]
                M_ch_basis = sp_basis_rows(M_ch, beta)
                child_bases.append((cid, M_ch, M_ch_basis))
                check_node(cid)
            for d in D:
                basis_md = sp_basis_rows(list(M) + [list(d)], beta)
                if any(sp_in_span(fv, basis_md, beta) for fv in real_F):
                    continue
                assert any(sp_is_sublattice(M_ch, basis_md, beta) for _, M_ch, _ in child_bases), \
                    f"Nodo {nid} de {path}: d={d} sin hijo que lo cubra!"

        elif kind == "full_rank":
            stats["full_rank"] += 1
            assert len(M) == beta
            det_M = abs(int(sp.Matrix(M).det()))
            assert det_M > 0 and det_M <= 64
            # Enumerar TODOS los superretículos de M usando SNF de SymPy (100% independiente!)
            from sympy.matrices.normalforms import smith_normal_decomp
            S_snf, U_snf, V_snf = smith_normal_decomp(sp.Matrix(M))
            ds = [int(abs(S_snf[i, i])) for i in range(beta)]
            # Representantes exactos de Z^beta / M: columnas de V_snf^{-1} combinadas con [0..d_i-1]!
            V_inv = V_snf.inv()
            V_inv_int = [[int(V_inv[i, j]) for j in range(beta)] for i in range(beta)]
            reps = []
            for tup in itertools.product(*(range(d) for d in ds)):
                vec = [sum(tup[j] * V_inv_int[j][k] for j in range(beta)) for k in range(beta)]
                reps.append(vec)
            assert len(reps) == det_M
            # BFS de todos los subgrupos de Z^beta / M
            H_M = tuple(tuple(r) for r in M_basis)
            subgroups = {H_M}
            queue = [M_basis]
            while queue:
                cur = queue.pop()
                for v in reps:
                    if sp_in_span(v, cur, beta):
                        continue
                    nxt = sp_basis_rows(list(cur) + [v], beta)
                    H_nxt = tuple(tuple(r) for r in nxt)
                    if H_nxt not in subgroups:
                        subgroups.add(H_nxt)
                        queue.append(nxt)
            # Verificar CADA superretículo simple directamente en el grafo derivado!
            for H_L in subgroups:
                L_rows = [list(r) for r in H_L]
                if any(sp_in_span(fv, L_rows, beta) for fv in real_F):
                    continue
                clen = _check_derived_graph_has_pow2(n, edges, edge_vec, beta, L_rows)
                stats["max_len"] = max(stats["max_len"], clen)
        else:
            raise AssertionError(f"Tipo de nodo desconocido: {kind}")

        state[nid] = 2

    check_node(cert["root_id"])
    return stats


def verificar_todos(datos_dir: str = None):
    if datos_dir is None:
        datos_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")
    y_graphs = make_Y_multigraphs()
    mapping = [
        ("theta3",   "cert_Y_theta3.json", "1. theta_3"),
        ("C4^(2,1)", "cert_Y_C4_21_a.json",  "3. C4_(2,1)"),
        ("C4^(2,1)", "cert_Y_C4_21_b.json",  "3. C4_(2,1)"),
        ("K4",       "cert_Y_M4.json",     "2. K4"),
        ("K4",       "cert_Y_K4.json",     "2. K4"),
        ("Q3",       "cert_Y_P4.json",     "10. Q3 (P4)"),
        ("Q3",       "cert_Y_Q3.json",     "10. Q3 (P4)"),
        ("K5",       "cert_Y_K5.json",     "5. K5"),
        ("K2,2,2",   "cert_Y_K222.json",   "8. K2,2,2"),
        ("P3",       "cert_Y_P3.json",     "6. P3"),
        ("K3,3",     "cert_Y_K33.json",    "7. K3,3 (M6)"),
        ("M8",       "cert_Y_M8.json",     "9. M8"),
        ("P5",       "cert_Y_P5.json",     "11. P5"),
        ("M10",      "cert_Y_M10.json",    "12. M10"),
    ]
    # Asegurar que cubrimos TODOS los archivos cert_Y_*.json en data/
    present = sorted(f for f in os.listdir(datos_dir) if f.startswith("cert_Y_") and f.endswith(".json"))
    expected = sorted(fname for _, fname, _ in mapping)
    assert present == expected, f"Faltan/sobran certificados: {set(present) ^ set(expected)}"

    t0 = time.time()
    for label, fname, y_key in mapping:
        n_exp, edges_exp, _ = y_graphs[y_key]
        G_exp = to_nx_multigraph(n_exp, edges_exp)
        st = verify_any_certificate_sympy(os.path.join(datos_dir, fname), G_exp)
        print(f"   {label:<9} {fname:<28} OK [SymPy] "
              f"(nodos={st['visited']}, full_rank={st['full_rank']}, max_len={st['max_len']})")
    print(f"   Total: {len(mapping)} certificados verificados independientemente con SymPy ({time.time() - t0:.2f} s)")


if __name__ == "__main__":
    verificar_todos()
