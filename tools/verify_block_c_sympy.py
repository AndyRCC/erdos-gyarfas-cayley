"""
verify_block_c_sympy.py — Second (SymPy) verifier of the block C figure-eight certificates of K_5 and K_{2,2,2}.
"""

from __future__ import annotations
import json
import os
import random
import time
from collections import defaultdict
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

from lattices_y import (
    HNF,
    MultigraphModel,
    Vec,
    canon_vec,
    enumerate_closed_walks,
    hnf_rows,
    vec_in_hnf,
)
from search_iii_xx import make_all_targets
from block_c_engine import (
    compute_M_sigma,
    extract_pair_f8_candidates,
    extract_pure_translate_f8_candidates,
    hnf_add_orbit,
    is_abelian_sublattice,
    mat_vec,
)


# ==============================================================================
# 1. Generación y serialización del árbol certificado de Bloque C
# ==============================================================================

def build_bloqueC_cert(name: str, model: MultigraphModel, order_sig: int) -> Dict[str, Any]:
    t0 = time.time()
    beta = model.beta
    M_sig = compute_M_sigma(model)
    diff_cols = [
        tuple(M_sig[i][j] - (1 if i == j else 0) for i in range(beta))
        for j in range(beta)
    ]

    walks4 = enumerate_closed_walks(model, 4, start_v=0, limit=5000)
    walks8 = enumerate_closed_walks(model, 8, start_v=0, limit=8000)
    walks16_hom = enumerate_closed_walks(model, 16, start_v=0, limit=800, only_homological=True)

    cands_tr = extract_pure_translate_f8_candidates(model, walks8 + walks16_hom)
    cands_pair4 = extract_pair_f8_candidates(model, walks4, max_pairs=4000)
    cands_pair8 = extract_pair_f8_candidates(model, walks8[:1500], max_pairs=6000)
    pool = cands_tr + cands_pair4 + cands_pair8
    pool.sort(key=lambda c: (len(c["D"]), c["length"]))

    memo: Dict[HNF, int] = {}
    nodes: List[Dict[str, Any]] = []
    stats = {"f8_leaves": 0, "branches": 0, "max_len": 0, "distinct_cands": 0}

    def serialize_cand(c: Dict[str, Any]) -> Dict[str, Any]:
        if c["type"] == "translate":
            return {
                "f8_type": "translate",
                "length": c["length"],
                "start_v": c["start_v"],
                "steps": [list(st) for st in c["steps"]],
                "shift_step": c["shift_step"],
                "shift_vec": list(c["shift_vec"]),
                "f_reqs": [list(f) for f in c["f_reqs"]],
                "D": [list(d) for d in sorted(c["D"])],
            }
        else:
            return {
                "f8_type": "pair",
                "length": c["length"],
                "start_v": c["start_v"],
                "steps1": [list(st) for st in c["steps1"]],
                "steps2": [list(st) for st in c["steps2"]],
                "f_reqs": [list(f) for f in c["f_reqs"]],
                "D": [list(d) for d in sorted(c["D"])],
            }

    def find_best_cand(M_lat: HNF):
        best = None
        best_key = None
        for c in pool:
            if not all(vec_in_hnf(f, M_lat) for f in c["f_reqs"]):
                continue
            if any(vec_in_hnf(d, M_lat) for d in c["D"]):
                continue
            surv_children: Dict[HNF, List[Vec]] = defaultdict(list)
            abelian_ds: List[Vec] = []
            for d in sorted(c["D"]):
                M_ch = hnf_add_orbit(M_lat, d, M_sig, beta, order_sig)
                if is_abelian_sublattice(M_ch, diff_cols):
                    abelian_ds.append(d)
                else:
                    surv_children[M_ch].append(d)
            key = (len(surv_children), len(c["D"]), c["length"])
            if best_key is None or key < best_key:
                best_key = key
                best = (c, surv_children, abelian_ds)
                if key[0] == 0:
                    return best
        return best

    def solve(M_lat: HNF) -> int:
        if M_lat in memo:
            return memo[M_lat]
        best = find_best_cand(M_lat)
        assert best is not None, f"Sin candidato para M={M_lat}"
        cand, surv_children, abelian_ds = best
        stats["max_len"] = max(stats["max_len"], cand["length"])

        if len(surv_children) == 0:
            stats["f8_leaves"] += 1
            nid = len(nodes)
            nd = {
                "id": nid,
                "kind": "f8_leaf",
                "M": [list(r) for r in M_lat],
                "rank": len(M_lat),
                "abelian_pruned_d": [list(d) for d in abelian_ds],
            }
            nd.update(serialize_cand(cand))
            nodes.append(nd)
            memo[M_lat] = nid
            return nid

        branches = []
        for M_ch, ds_for_ch in surv_children.items():
            cid = solve(M_ch)
            for d in ds_for_ch:
                branches.append({"d": list(d), "child_id": cid})
        branches.sort(key=lambda b: b["d"])

        stats["branches"] += 1
        nid = len(nodes)
        nd = {
            "id": nid,
            "kind": "branch",
            "M": [list(r) for r in M_lat],
            "rank": len(M_lat),
            "abelian_pruned_d": [list(d) for d in abelian_ds],
            "branches": branches,
        }
        nd.update(serialize_cand(cand))
        nodes.append(nd)
        memo[M_lat] = nid
        return nid

    root_id = solve(())
    return {
        "theorem": "S'-C (Bloque C del Lema S': figure-eight de C4, C8 o C16 en cubrimientos no abelianos)",
        "graph": {
            "name": model.name,
            "n": model.n,
            "edges": [list(e) for e in model.edges],
            "beta": model.beta,
            "edge_vec": [list(v) for v in model.edge_vec],
            "order_sigma": order_sig,
            "M_sigma": M_sig,
        },
        "root_id": root_id,
        "summary": {
            "total_unique_nodes": len(nodes),
            "branch_nodes": stats["branches"],
            "f8_leaves": stats["f8_leaves"],
            "full_rank_leaves": 0,
            "max_cycle_len": stats["max_len"],
            "elapsed_s": round(time.time() - t0, 3),
        },
        "nodes": nodes,
    }


# ==============================================================================
# 2. VERIFICADOR 100% INDEPENDIENTE (SymPy, cero código de lattices_y)
# ==============================================================================

def _sp_canon(v: Sequence[int]) -> Tuple[int, ...]:
    t = tuple(int(x) for x in v)
    for c in t:
        if c < 0:
            return tuple(-x for x in t)
        if c > 0:
            return t
    return t


def _sp_vec_in_lat(vec: Sequence[int], basis_rows: Sequence[Sequence[int]]) -> bool:
    if all(x == 0 for x in vec):
        return True
    if not basis_rows:
        return False
    M_mat = sp.Matrix(basis_rows)
    assert M_mat.rank() == M_mat.rows
    v_col = sp.Matrix(vec)
    try:
        sol, params = M_mat.T.gauss_jordan_solve(v_col)
    except ValueError:
        return False
    assert len(params) == 0
    if M_mat.T * sol != v_col:
        return False
    return all(val.is_integer for val in sol)


def _sp_hnf_basis(rows: Sequence[Sequence[int]], beta: int) -> List[List[int]]:
    nz = [list(r) for r in rows if any(c != 0 for c in r)]
    if not nz:
        return []
    H = hermite_normal_form(sp.Matrix(nz).T, check_rank=False)
    return [[int(H[i, j]) for i in range(beta)] for j in range(H.cols)]


def _sp_same_lattice(rows1: Sequence[Sequence[int]], rows2: Sequence[Sequence[int]], beta: int) -> bool:
    return all(_sp_vec_in_lat(r, rows2) for r in rows1) and all(_sp_vec_in_lat(r, rows1) for r in rows2)


def _sp_trace_walk(edges, edge_vec, beta: int, sv: int, steps):
    L = len(steps)
    assert L in (4, 8, 16), f"Largo {L} no permitido!"
    for i in range(L):
        e1, d1 = steps[i]
        e2, d2 = steps[(i + 1) % L]
        assert d1 in (1, -1)
        assert not (e1 == e2 and d1 == -d2), f"Backtracking en pos {i}!"
    cur_v = sv
    cur_x = [0] * beta
    states = []
    for eid, d in steps:
        states.append((cur_v, tuple(cur_x)))
        u, w = edges[eid]
        ev = edge_vec[eid]
        if d == 1:
            assert cur_v == u
            cur_v = w
            cur_x = [cur_x[c] + ev[c] for c in range(beta)]
        else:
            assert cur_v == w
            cur_v = u
            cur_x = [cur_x[c] - ev[c] for c in range(beta)]
    assert cur_v == sv, "Caminata no cierra en sv!"
    fw = tuple(cur_x)
    D: Set[Tuple[int, ...]] = set()
    for a in range(L):
        va, xa = states[a]
        for b in range(a + 1, L):
            vb, xb = states[b]
            if va == vb:
                diff = tuple(xa[c] - xb[c] for c in range(beta))
                assert any(c != 0 for c in diff), "0 ∈ D(W)!"
                D.add(_sp_canon(diff))
    return fw, D, states


def independent_verify_bloqueC_cert(cert: Dict[str, Any]) -> None:
    g = cert["graph"]
    n = g["n"]
    edges = g["edges"]
    beta = g["beta"]
    edge_vec = g["edge_vec"]
    ord_sig = g["order_sigma"]
    M_sig = sp.Matrix(g["M_sigma"])

    # 1. Verificar que el grafo es simple y coincide con Cay(Z_n, {±1, ±2}) para n ∈ {5, 6}!
    assert n in (5, 6) and ord_sig == n
    expected_edges = {(min(u, (u + d) % n), max(u, (u + d) % n)) for u in range(n) for d in (1, 2)}
    actual_edges = {(min(u, v), max(u, v)) for u, v in edges}
    assert len(edges) == len(actual_edges) == len(expected_edges) and actual_edges == expected_edges
    assert len(edges) - n + 1 == beta

    # 2. Verificar árbol generador y recomputar M_sigma desde cero!
    step_vec = {}
    tree_adj = [[] for _ in range(n)]
    co_edges = {}
    for eid, (u, v) in enumerate(edges):
        ev = tuple(edge_vec[eid])
        step_vec[(u, v)] = ev
        step_vec[(v, u)] = tuple(-c for c in ev)
        if all(c == 0 for c in ev):
            tree_adj[u].append(v)
            tree_adj[v].append(u)
        else:
            assert sum(abs(c) for c in ev) == 1 and 1 in ev
            co_edges[ev.index(1)] = (u, v)
    assert len(co_edges) == beta
    parent = {0: None}
    q = [0]
    while q:
        u = q.pop()
        for w in tree_adj[u]:
            if w not in parent:
                parent[w] = u
                q.append(w)
    assert len(parent) == n
    def path0(v):
        p = []
        while v is not None:
            p.append(v); v = parent[v]
        return p[::-1]
    def whom(vs):
        acc = [0] * beta
        for i in range(len(vs) - 1):
            sv = step_vec[(vs[i], vs[i + 1])]
            for c in range(beta): acc[c] += sv[c]
        return acc
    recomp_cols = []
    for j in range(beta):
        u, v = co_edges[j]
        cyc = path0(u) + path0(v)[::-1]
        assert whom(cyc) == [1 if c == j else 0 for c in range(beta)]
        recomp_cols.append(whom([(z + 1) % n for z in cyc]))
    M_recomp = sp.Matrix([[recomp_cols[j][i] for j in range(beta)] for i in range(beta)])
    assert M_recomp == M_sig, "M_sigma no coincide con el recálculo desde cero!"
    assert M_sig ** ord_sig == sp.eye(beta)
    assert abs(int(M_sig.det())) == 1
    diff_cols = [[int((M_sig - sp.eye(beta))[i, j]) for i in range(beta)] for j in range(beta)]

    # 3. Verificar DAG acíclico, invariancia de M bajo M_sigma, cada candidato figure-eight y cada rama!
    nodes = {nd["id"]: nd for nd in cert["nodes"]}
    root = nodes[cert["root_id"]]
    assert root["M"] == []
    state: Dict[int, int] = {}

    def verify_node(nid: int):
        st = state.get(nid, 0)
        if st == 2:
            return
        assert st == 0, f"Ciclo en DAG en nodo {nid}!"
        state[nid] = 1
        nd = nodes[nid]
        M = nd["M"]
        if M:
            assert sp.Matrix(M).rank() == len(M)
            # Comprobar que M es M_sigma-invariante
            for row in M:
                img = [int(x) for x in (M_sig * sp.Matrix(row))]
                assert _sp_vec_in_lat(img, M), f"Nodo {nid}: M no es M_sigma-invariante!"

        # Recalcular f_reqs y D_f8 desde cero
        if nd["f8_type"] == "translate":
            fw, D_w, states = _sp_trace_walk(edges, edge_vec, beta, nd["start_v"], nd["steps"])
            j = nd["shift_step"]
            assert 1 <= j < len(states) and states[j][0] == nd["start_v"]
            s_vec = states[j][1]
            assert any(c != 0 for c in s_vec)
            D_f8 = set(D_w)
            for a, (va, xa) in enumerate(states):
                for b, (vb, xb) in enumerate(states):
                    if va != vb or (a == 0 and b == j):
                        continue
                    diff = tuple(xa[c] - xb[c] + s_vec[c] for c in range(beta))
                    assert any(c != 0 for c in diff), f"Nodo {nid}: 0 ∈ D_f8!"
                    D_f8.add(_sp_canon(diff))
            f_reqs = [fw]
        elif nd["f8_type"] == "pair":
            fw1, D1, st1 = _sp_trace_walk(edges, edge_vec, beta, nd["start_v"], nd["steps1"])
            fw2, D2, st2 = _sp_trace_walk(edges, edge_vec, beta, nd["start_v"], nd["steps2"])
            assert len(nd["steps1"]) == len(nd["steps2"]) == nd["length"]
            e1s = {nd["steps1"][0][0], nd["steps1"][-1][0]}
            e2s = {nd["steps2"][0][0], nd["steps2"][-1][0]}
            assert len(e1s) == 2 and len(e2s) == 2 and e1s.isdisjoint(e2s)
            D_f8 = set(D1) | set(D2)
            for a, (va, xa) in enumerate(st1):
                for b, (vb, xb) in enumerate(st2):
                    if va != vb or (a == 0 and b == 0):
                        continue
                    diff = tuple(xa[c] - xb[c] for c in range(beta))
                    assert any(c != 0 for c in diff), f"Nodo {nid}: 0 ∈ D_cross!"
                    D_f8.add(_sp_canon(diff))
            f_reqs = [fw1, fw2]
        else:
            raise AssertionError(f"f8_type desconocido: {nd['f8_type']}")

        # Comprobar f_reqs ⊆ M y D_f8 ∩ M = ∅
        for f in f_reqs:
            assert _sp_vec_in_lat(f, M), f"Nodo {nid}: f={f} ∉ M!"
        for d in D_f8:
            assert not _sp_vec_in_lat(d, M), f"Nodo {nid}: d={d} ∈ M!"

        # Comprobar que TODOS los d ∈ D_f8 están cubiertos (o bien matados como hoja abeliana, o bien ramificados!)
        covered: Set[Tuple[int, ...]] = set()
        for d_raw in nd["abelian_pruned_d"]:
            d = _sp_canon(d_raw)
            covered.add(d)
            orb = [list(r) for r in M]
            cur = sp.Matrix(d)
            for _ in range(ord_sig):
                orb.append([int(x) for x in cur])
                cur = M_sig * cur
            basis = _sp_hnf_basis(orb, beta)
            assert all(_sp_vec_in_lat(col, basis) for col in diff_cols), \
                f"Nodo {nid}: d={d} marcado como abeliano pero (M_sig - I)Z^beta ⊈ M + <orb(d)>!"

        if nd["kind"] == "branch":
            for br in nd["branches"]:
                d = _sp_canon(br["d"])
                covered.add(d)
                orb = [list(r) for r in M]
                cur = sp.Matrix(d)
                for _ in range(ord_sig):
                    orb.append([int(x) for x in cur])
                    cur = M_sig * cur
                basis = _sp_hnf_basis(orb, beta)
                M_child = nodes[br["child_id"]]["M"]
                assert _sp_same_lattice(M_child, basis, beta), \
                    f"Nodo {nid}: M_child != M + <orb({d})>!"
                verify_node(br["child_id"])
        else:
            assert nd["kind"] == "f8_leaf"

        assert covered == D_f8, f"Nodo {nid}: faltan vectores de D_f8 por cubrir: {D_f8 - covered}"
        state[nid] = 2

    verify_node(cert["root_id"])


# ==============================================================================
# 3. PRUEBA DIRECTA EN GRUPOS METABELIANOS NO ABELIANOS REALES (SIN RETÍCULOS)
# ==============================================================================

def verify_cert_on_real_group(cert: Dict[str, Any], name: str, id_g, x, y, g_mul, g_inv) -> Tuple[int, str]:
    """
    Navega el certificado JSON sobre un grupo metabeliano NO ABELIANO real K con generadores
    x (proyecta a +1 mod n) e y (proyecta a +2 mod n), extrae la figure-eight concreta en K
    y verifica directamente multiplicando elementos del grupo que:
      |V(C1)| == |V(C2)| == L, V(C1) ∩ V(C2) == {e}, |V(C1) ∪ V(C2)| == 2L - 1!
    """
    g = cert["graph"]
    n = g["n"]
    edges = g["edges"]
    beta = g["beta"]
    edge_vec = g["edge_vec"]
    nodes = {nd["id"]: nd for nd in cert["nodes"]}

    X, Y = g_inv(x), g_inv(y)
    # Mapa de cada paso dirigido (u -> v) en Y = Cay(Z_n, {±1, ±2}) al generador en K
    step_gen = {}
    for u in range(n):
        step_gen[(u, (u + 1) % n)] = x
        step_gen[(u, (u - 1) % n)] = X
        step_gen[(u, (u + 2) % n)] = y
        step_gen[(u, (u - 2) % n)] = Y

    # Calcular el valor en A ⊆ K de los beta ciclos fundamentales e_0..e_{beta-1}!
    tree_adj = [[] for _ in range(n)]
    co_edges = {}
    for eid, (u, v) in enumerate(edges):
        ev = edge_vec[eid]
        if all(c == 0 for c in ev):
            tree_adj[u].append(v)
            tree_adj[v].append(u)
        else:
            co_edges[ev.index(1)] = (u, v)

    parent = {0: None}
    q = [0]
    while q:
        u = q.pop()
        for w in tree_adj[u]:
            if w not in parent:
                parent[w] = u
                q.append(w)

    def path0(v):
        p = []
        while v is not None:
            p.append(v); v = parent[v]
        return p[::-1]

    def eval_vertex_path(vs):
        cur = id_g
        for i in range(len(vs) - 1):
            cur = g_mul(cur, step_gen[(vs[i], vs[i + 1])])
        return cur

    # Valores en A de e_0..e_{beta-1} (todos en A = ker(K -> Z_n), que es abeliano!)
    a_basis = []
    for j in range(beta):
        u, v = co_edges[j]
        cyc = path0(u) + path0(v)[::-1]
        a_basis.append(eval_vertex_path(cyc))
    # Verificar que a_basis conmutan (están en A abeliano)
    for i in range(beta):
        for j in range(i + 1, beta):
            assert g_mul(a_basis[i], a_basis[j]) == g_mul(a_basis[j], a_basis[i])

    def eval_vec(coeffs):
        cur = id_g
        for c, ag in zip(coeffs, a_basis):
            if c > 0:
                for _ in range(c): cur = g_mul(cur, ag)
            elif c < 0:
                agi = g_inv(ag)
                for _ in range(-c): cur = g_mul(cur, agi)
        return cur

    # Navegar el certificado hasta encontrar el nodo que certifica la figure-eight en K!
    cur_id = cert["root_id"]
    chosen = None
    while True:
        nd = nodes[cur_id]
        # Verificar si algún d ∈ D se anula en K
        hit_child = None
        if nd["kind"] == "branch":
            for br in nd["branches"]:
                if eval_vec(br["d"]) == id_g:
                    hit_child = br["child_id"]
                    break
        # Verificar que ningún d podado como abeliano se anula (¡porque K es no abeliano!)
        for d in nd["abelian_pruned_d"]:
            assert eval_vec(d) != id_g, f"¡Grupo no abeliano {name} anuló vector abeliano {d}!"
        if hit_child is None:
            chosen = nd
            break
        cur_id = hit_child

    # Extraer los vértices REALES en K de C1 y C2 y verificar la figure-eight directamente!
    def trace_in_K(sv, steps):
        # Empezamos en r(sv) = eval_vertex_path(path0(sv)) para anclar el vértice base sv
        # (o simplemente en id_g y trasladar!)
        cur_v = sv
        cur_g = id_g
        vs = []
        for eid, d in steps:
            vs.append(cur_g)
            u, w = edges[eid]
            nxt = w if d == 1 else u
            assert cur_v == (u if d == 1 else w)
            cur_g = g_mul(cur_g, step_gen[(cur_v, nxt)])
            cur_v = nxt
        assert cur_v == sv and cur_g == id_g, f"Caminata no cerró en {name}!"
        assert len(set(vs)) == len(steps), f"Caminata no simple en {name}!"
        return vs

    L = chosen["length"]
    if chosen["f8_type"] == "translate":
        vs1 = trace_in_K(chosen["start_v"], chosen["steps"])
        v_shift = vs1[chosen["shift_step"]]
        vi = g_inv(v_shift)
        vs2 = [g_mul(vi, z) for z in vs1]
    else:
        vs1 = trace_in_K(chosen["start_v"], chosen["steps1"])
        vs2 = trace_in_K(chosen["start_v"], chosen["steps2"])

    s1, s2 = set(vs1), set(vs2)
    assert len(s1) == L and len(s2) == L
    assert s1 & s2 == {id_g}, f"¡Intersección != {{e}} en {name}: |inter|={len(s1 & s2)}!"
    assert len(s1 | s2) == 2 * L - 1
    return L, chosen["f8_type"]


def run_real_group_tests(cert_K5, cert_K222):
    print("\n[3] Verificación directa de los certificados en grupos metabelianos no abelianos REALES:")
    from verificar_R6_405_y_Dp_v2 import build_K405
    from refutar_lemaS_K5_v2 import build_K5_cover_group

    # --- Grupos reales sobre K_5 ---
    # 1. K_405 (R6, orden impar 405, SIN C4 ni C8!)
    id_g, S, g_mul, g_inv, _ = build_K405()
    L, tp = verify_cert_on_real_group(cert_K5, "K_405 (405, R6!)", id_g, S[0], S[2], g_mul, g_inv)
    print(f"    K_405 (orden 405, impar, sin C4/C8) -> figure-eight REAL verificada: C{L} ({tp})")

    # 2. Gamma_2(K_5) (320) y Gamma_3(K_5) (3645)
    for N in (2, 3):
        info = build_K5_cover_group(N)
        L, tp = verify_cert_on_real_group(cert_K5, f"Gamma_{N}(K_5)", info["id_g"], info["S"][0], info["S"][2], info["g_mul"], info["g_inv"])
        print(f"    Gamma_{N}(K_5) (orden {info['order']}) -> figure-eight REAL verificada: C{L} ({tp})")

    # 3. C_p ⋊ C_5 (p = 11, 31, 41, 61) con múltiples raíces de orden 5
    for p, r in [(11, 3), (11, 4), (31, 2), (31, 4), (41, 10), (61, 9)]:
        assert pow(r, 5, p) == 1 and r != 1
        def mk_frob(p=p, r=r):
            def mul(a, b): return ((a[0] + pow(r, a[1], p) * b[0]) % p, (a[1] + b[1]) % 5)
            def inv(a):
                nk = (-a[1]) % 5
                return ((-pow(r, nk, p) * a[0]) % p, nk)
            return (0, 0), (0, 1), (1, 2), mul, inv
        id0, x0, y0, m0, i0 = mk_frob()
        L, tp = verify_cert_on_real_group(cert_K5, f"C_{p}⋊C_5 (r={r})", id0, x0, y0, m0, i0)
        print(f"    C_{p} ⋊ C_5 (r={r}, orden {5*p}) -> figure-eight REAL verificada: C{L} ({tp})")

    # 4. F_5^4 ⋊ C_5 (orden 3125, impar!) — cociente irreducible de Gamma_5(K_5)? No: F_5[t]/((t-1)^4) o F_2^4 ⋊ C_5 (orden 80)
    # F_2[t]/(t^4+t^3+t^2+t+1) ⋊ C_5 (orden 80)
    def mul_t2(v):
        a0, a1, a2, a3 = v
        return (a3, a0 ^ a3, a1 ^ a3, a2 ^ a3)
    def mul_tk2(v, k):
        for _ in range(k % 5): v = mul_t2(v)
        return v
    def m80(a, b):
        tv = mul_tk2(b[0], a[1])
        return (tuple(a[0][i] ^ tv[i] for i in range(4)), (a[1] + b[1]) % 5)
    def i80(a):
        nk = (-a[1]) % 5
        return (mul_tk2(a[0], nk), nk)
    L, tp = verify_cert_on_real_group(cert_K5, "F_16 ⋊ C_5 (80)", ((0,0,0,0), 0), ((0,0,0,0), 1), ((1,0,0,0), 2), m80, i80)
    print(f"    F_16 ⋊ C_5 (orden 80) -> figure-eight REAL verificada: C{L} ({tp})")

    # --- Grupos reales sobre K_{2,2,2} ---
    # 5. C_p ⋊ C_6 (orden 6p) para p = 3 (orden 18, mínimo posible!), 7, 13, 19, 37 y varios r de orden 2, 3 o 6!
    for p, r in [(3, 2), (5, 4), (7, 2), (7, 3), (7, 6), (13, 3), (13, 4), (13, 12), (19, 7), (19, 11), (37, 10)]:
        assert pow(r, 6, p) == 1 and r != 1
        def mk_f6(p=p, r=r):
            def mul(a, b): return ((a[0] + pow(r, a[1], p) * b[0]) % p, (a[1] + b[1]) % 6)
            def inv(a):
                nk = (-a[1]) % 6
                return ((-pow(r, nk, p) * a[0]) % p, nk)
            return (0, 0), (0, 1), (1, 2), mul, inv
        id0, x0, y0, m0, i0 = mk_f6()
        L, tp = verify_cert_on_real_group(cert_K222, f"C_{p}⋊C_6 (r={r})", id0, x0, y0, m0, i0)
        print(f"    C_{p} ⋊ C_6 (r={r}, orden {6*p}) -> figure-eight REAL verificada: C{L} ({tp})")

    # 6. F_3[t]/(t^2+t+1) ⋊ C_6 y F_3[t]/(t^2-t+1) ⋊ C_6 (orden 54, t de orden 6!)
    # t^2 - t + 1 = 0 mod 3 => t^2 = t - 1 => t^3 = -1, t^6 = 1!
    def mt3(v): return ((-v[1]) % 3, (v[0] + v[1]) % 3)
    def mtk3(v, k):
        for _ in range(k % 6): v = mt3(v)
        return v
    def m54(a, b):
        tv = mtk3(b[0], a[1])
        return (((a[0][0] + tv[0]) % 3, (a[0][1] + tv[1]) % 3), (a[1] + b[1]) % 6)
    def i54(a):
        nk = (-a[1]) % 6
        return (mtk3(((-a[0][0]) % 3, (-a[0][1]) % 3), nk), nk)
    L, tp = verify_cert_on_real_group(cert_K222, "F_9 ⋊ C_6 (54)", ((0,0), 0), ((0,0), 1), ((1,0), 2), m54, i54)
    print(f"    F_9 ⋊ C_6 (orden 54) -> figure-eight REAL verificada: C{L} ({tp})")


def main():
    os.makedirs("data", exist_ok=True)
    models = make_all_targets()
    print("=" * 78)
    print("BLOQUE C DEL LEMA S′: CERTIFICADOS EXACTOS DE FIGURE-EIGHTS PARA K_5 Y K_{2,2,2}")
    print("=" * 78)

    certs = {}
    for name, slug, ord_sig in [("K5", "K5", 5), ("K2,2,2", "K222", 6)]:
        cert = build_bloqueC_cert(name, models[name], ord_sig)
        out_path = os.path.join("data", f"cert_f8_{slug}.json")
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(cert, fh, indent=2)
        t1 = time.time()
        independent_verify_bloqueC_cert(cert)
        t2 = time.time()
        sm = cert["summary"]
        print(f"\n[{name}] -> {out_path}")
        print(f"  Árbol: {sm['total_unique_nodes']} nodos únicos "
              f"(ramif={sm['branch_nodes']}, hojas-f8-0hijos={sm['f8_leaves']}, hojas-full-rank={sm['full_rank_leaves']})")
        print(f"  Largo máximo de ciclo: {sm['max_cycle_len']} | generación: {sm['elapsed_s']}s")
        print(f"  Verificador SymPy 100% independiente: OK ({t2 - t1:.2f}s)")
        certs[name] = cert

    run_real_group_tests(certs["K5"], certs["K2,2,2"])


if __name__ == "__main__":
    main()
