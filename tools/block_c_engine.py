"""
block_c_engine.py — Exact engine of decision trees certifying figure-eights of length 4, 8 or 16 in every non-abelian
abelian covering (Cayley) of K_5 and K_{2,2,2} (block C of Lemma S').
"""

from __future__ import annotations
import json
import os
import time
from collections import defaultdict
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from lattices_y import (
    HNF,
    MultigraphModel,
    Vec,
    canon_vec,
    enumerate_closed_walks,
    hnf_add_vec,
    hnf_det,
    hnf_rows,
    vec_in_hnf,
)
from search_iii_xx import find_simple_cycles_in_Y, make_all_targets


def compute_M_sigma(model: MultigraphModel) -> List[List[int]]:
    """
    Calcula la matriz exacta M_sigma ∈ GL(beta, Z) inducida sobre H_1(Y; Z) ≅ Z^beta
    por el automorfismo de traslación sigma(v) = (v + 1) % n de Y ∈ {K_5, K_{2,2,2}}.
    Para cada co-arista e_j = (u -> v), el ciclo fundamental C_j es:
       path_T(0 -> u) + (u -> v) + path_T(v -> 0),
    cuyo vector de homología es el j-ésimo vector canónico e_j ∈ Z^beta.
    La columna j de M_sigma es la homología del ciclo trasladado sigma(C_j)!
    """
    n = model.n
    beta = model.beta
    # Construir mapa de aristas dirigidas (u, v) -> vector edge_vec (grafo simple!)
    step_vec: Dict[Tuple[int, int], Vec] = {}
    tree_adj: List[List[int]] = [[] for _ in range(n)]
    co_edges: Dict[int, Tuple[int, int]] = {}
    for eid, (u, v) in enumerate(model.edges):
        ev = model.edge_vec[eid]
        step_vec[(u, v)] = ev
        step_vec[(v, u)] = tuple(-c for c in ev)
        if all(c == 0 for c in ev):
            tree_adj[u].append(v)
            tree_adj[v].append(u)
        else:
            coord = ev.index(1)
            co_edges[coord] = (u, v)

    # Caminos únicos en el árbol T desde 0 hasta cada vértice v
    parent = {0: None}
    q = [0]
    while q:
        u = q.pop()
        for w in tree_adj[u]:
            if w not in parent:
                parent[w] = u
                q.append(w)

    def path_0_to(v: int) -> List[int]:
        p = []
        cur = v
        while cur is not None:
            p.append(cur)
            cur = parent[cur]
        p.reverse()
        return p

    def walk_hom(vs: List[int]) -> Vec:
        acc = [0] * beta
        for i in range(len(vs) - 1):
            sv = step_vec[(vs[i], vs[i + 1])]
            for c in range(beta):
                acc[c] += sv[c]
        return tuple(acc)

    cols = []
    for j in range(beta):
        u, v = co_edges[j]
        cyc = path_0_to(u) + path_0_to(v)[::-1]
        assert walk_hom(cyc) == tuple(1 if c == j else 0 for c in range(beta))
        sig_cyc = [(z + 1) % n for z in cyc]
        cols.append(walk_hom(sig_cyc))

    M = [[cols[j][i] for j in range(beta)] for i in range(beta)]
    return M


def mat_vec(M: List[List[int]], v: Sequence[int]) -> Vec:
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def hnf_add_orbit(M_lat: HNF, v: Vec, M_sig: List[List[int]], beta: int, order_sig: int) -> HNF:
    """Devuelve la HNF de M_lat + <v, M_sig v, ..., M_sig^{order-1} v>."""
    rows = list(M_lat)
    cur = v
    for _ in range(order_sig):
        rows.append(cur)
        cur = mat_vec(M_sig, cur)
    return hnf_rows(rows, beta)


def is_abelian_sublattice(M_lat: HNF, diff_cols: List[Vec]) -> bool:
    """Comprueba si (M_sigma - I) Z^beta ⊆ M_lat (lo que fuerza que K sea abeliano!)."""
    return all(vec_in_hnf(col, M_lat) for col in diff_cols)


def extract_pure_translate_f8_candidates(
    model: MultigraphModel,
    walks: List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]],
) -> List[Dict[str, Any]]:
    """
    A partir de una lista de caminatas cerradas (sv, steps, fw, D), extrae TODOS los candidatos
    válidos de Tipo 1 (figure-eight por traslación pura de cubierta W ∪ (W - x_j) en v_j = sv).
    """
    beta = model.beta
    cands = []
    seen = set()
    for sv, steps, fw, D in walks:
        L = len(steps)
        cur_v = sv
        cur_x = (0,) * beta
        states = []
        for eid, d in steps:
            states.append((cur_v, cur_x))
            u, w = model.edges[eid]
            ev = model.edge_vec[eid]
            if d == 1:
                cur_v = w
                cur_x = tuple(cur_x[c] + ev[c] for c in range(beta))
            else:
                cur_v = u
                cur_x = tuple(cur_x[c] - ev[c] for c in range(beta))
        assert cur_v == sv and cur_x == fw

        for j in range(1, L):
            if states[j][0] != sv:
                continue
            s_vec = states[j][1]
            if all(c == 0 for c in s_vec):
                continue
            # Calcular D_f8(W, j)
            D_f8: Set[Vec] = set(D)
            ok = True
            for a, (va, xa) in enumerate(states):
                for b, (vb, xb) in enumerate(states):
                    if va != vb or (a == 0 and b == j):
                        continue
                    diff = tuple(xa[c] - xb[c] + s_vec[c] for c in range(beta))
                    if all(c == 0 for c in diff):
                        ok = False
                        break
                    D_f8.add(canon_vec(diff))
                if not ok:
                    break
            if not ok:
                continue
            D_f8_fs = frozenset(D_f8)
            sig = (L, (canon_vec(fw),), D_f8_fs)
            if sig not in seen:
                seen.add(sig)
                cands.append({
                    "type": "translate",
                    "length": L,
                    "start_v": sv,
                    "steps": steps,
                    "shift_step": j,
                    "shift_vec": s_vec,
                    "f_reqs": (fw,),
                    "D": D_f8_fs,
                })
    return cands


def extract_pair_f8_candidates(
    model: MultigraphModel,
    walks: List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]],
    max_pairs: int = 8000,
) -> List[Dict[str, Any]]:
    """
    Extrae candidatos de Tipo 2: pares (W1, W2) de dos caminatas del mismo largo en v_0 = 0
    con aristas incidentes disjuntas en v_0 y 0 ∉ D_cross(W1, W2).
    """
    beta = model.beta
    # Agrupar caminatas con sv == 0 por largo y par de aristas en 0
    by_len_pair: Dict[int, Dict[Tuple[int, int], List[Any]]] = defaultdict(lambda: defaultdict(list))
    for sv, steps, fw, D in walks:
        if sv != 0:
            continue
        L = len(steps)
        e_start = steps[0][0]
        e_end = steps[-1][0]
        if e_start == e_end:
            continue
        epair = (min(e_start, e_end), max(e_start, e_end))
        # Precalcular estados
        cur_v = sv
        cur_x = (0,) * beta
        states = []
        for eid, d in steps:
            states.append((cur_v, cur_x))
            u, w = model.edges[eid]
            ev = model.edge_vec[eid]
            if d == 1:
                cur_v = w
                cur_x = tuple(cur_x[c] + ev[c] for c in range(beta))
            else:
                cur_v = u
                cur_x = tuple(cur_x[c] - ev[c] for c in range(beta))
        by_len_pair[L][epair].append((steps, fw, D, states))

    cands = []
    seen = set()
    for L, pair_map in by_len_pair.items():
        epairs = list(pair_map.keys())
        for i in range(len(epairs)):
            p1 = epairs[i]
            for j in range(i + 1, len(epairs)):
                p2 = epairs[j]
                if p1[0] in p2 or p1[1] in p2:
                    continue  # comparten arista en 0
                for steps1, fw1, D1, st1 in pair_map[p1]:
                    for steps2, fw2, D2, st2 in pair_map[p2]:
                        if len(cands) >= max_pairs:
                            return cands
                        D_all: Set[Vec] = set(D1) | set(D2)
                        ok = True
                        for a, (va, xa) in enumerate(st1):
                            for b, (vb, xb) in enumerate(st2):
                                if va != vb or (a == 0 and b == 0):
                                    continue
                                diff = tuple(xa[c] - xb[c] for c in range(beta))
                                if all(c == 0 for c in diff):
                                    ok = False
                                    break
                                D_all.add(canon_vec(diff))
                            if not ok:
                                break
                        if not ok:
                            continue
                        D_fs = frozenset(D_all)
                        f_key = tuple(sorted({canon_vec(fw1), canon_vec(fw2)}))
                        sig = (L, f_key, D_fs)
                        if sig not in seen:
                            seen.add(sig)
                            cands.append({
                                "type": "pair",
                                "length": L,
                                "start_v": 0,
                                "steps1": steps1,
                                "steps2": steps2,
                                "f_reqs": (fw1, fw2),
                                "D": D_fs,
                            })
    return cands


def solve_bloqueC_for(name: str, model: MultigraphModel, order_sig: int):
    t0 = time.time()
    beta = model.beta
    M_sig = compute_M_sigma(model)
    # Comprobar M_sig^order_sig == I
    for j in range(beta):
        v = tuple(1 if c == j else 0 for c in range(beta))
        cur = v
        for _ in range(order_sig):
            cur = mat_vec(M_sig, cur)
        assert cur == v, f"M_sig^{order_sig} != I en {name}!"

    # Columnas de (M_sig - I): si todas están en M_lat, entonces K es abeliano!
    diff_cols = [
        tuple(M_sig[i][j] - (1 if i == j else 0) for i in range(beta))
        for j in range(beta)
    ]

    # Construir pool de candidatos figure-eight de largos 4, 8, 16!
    print(f"\n[{name}] (|V|={model.n}, beta={beta}, ord(sigma)={order_sig}): construyendo pool de figure-eights...")
    walks4 = enumerate_closed_walks(model, 4, start_v=0, limit=5000)
    walks8 = enumerate_closed_walks(model, 8, start_v=0, limit=8000)
    walks16_hom = enumerate_closed_walks(model, 16, start_v=0, limit=800, only_homological=True)

    cands_tr = extract_pure_translate_f8_candidates(model, walks8 + walks16_hom)
    cands_pair4 = extract_pair_f8_candidates(model, walks4, max_pairs=4000)
    cands_pair8 = extract_pair_f8_candidates(model, walks8[:1500], max_pairs=6000)
    pool = cands_tr + cands_pair4 + cands_pair8
    pool.sort(key=lambda c: (len(c["D"]), c["length"]))
    print(f"  Pool inicial: {len(cands_tr)} trasl-pura (C8/C16) + {len(cands_pair4)} pares-C4 + {len(cands_pair8)} pares-C8 = {len(pool)} candidatos ({time.time()-t0:.2f}s)")
    # Comprobar cuántos candidatos funcionan ya en M = {0} (raíz)!
    root_cands = [c for c in pool if all(all(x == 0 for x in f) for f in c["f_reqs"])]
    print(f"  Candidatos homológicamente triviales (válidos en raíz M={{0}}): {len(root_cands)} | min |D| = {min(len(c['D']) for c in root_cands) if root_cands else None}")

    # Búsqueda del árbol de decisión con clausura bajo M_sigma y poda de hojas abelianas!
    memo: Dict[HNF, int] = {}
    nodes: List[Dict[str, Any]] = []
    stats = {"abelian_leaves": 0, "word_leaves": 0, "branches": 0, "failed": 0, "max_len": 0}

    def find_best_cand(M_lat: HNF):
        best = None
        best_key = None
        for c in pool:
            if not all(vec_in_hnf(f, M_lat) for f in c["f_reqs"]):
                continue
            if any(vec_in_hnf(d, M_lat) for d in c["D"]):
                continue
            # Calcular hijos ÚNICOS tras clausura por M_sigma y poda abeliana!
            surv_children: Dict[HNF, Vec] = {}
            for d in c["D"]:
                M_ch = hnf_add_orbit(M_lat, d, M_sig, beta, order_sig)
                if is_abelian_sublattice(M_ch, diff_cols):
                    continue
                if M_ch not in surv_children:
                    surv_children[M_ch] = d
            key = (len(surv_children), len(c["D"]), c["length"])
            if best_key is None or key < best_key:
                best_key = key
                best = (c, surv_children)
                if key[0] == 0:
                    return best
        return best

    def solve(M_lat: HNF, depth: int = 0) -> Optional[int]:
        if M_lat in memo:
            return memo[M_lat]
        if is_abelian_sublattice(M_lat, diff_cols):
            stats["abelian_leaves"] += 1
            nid = len(nodes)
            nodes.append({"id": nid, "kind": "abelian_leaf", "M": [list(r) for r in M_lat]})
            memo[M_lat] = nid
            return nid
        if len(nodes) > 4000:
            return None

        best = find_best_cand(M_lat)
        if best is None:
            stats["failed"] += 1
            print(f"  [!] Sin candidato en depth={depth}, rank={len(M_lat)}, det={hnf_det(M_lat, beta) if len(M_lat)==beta else '?'}, M={M_lat}")
            return None

        cand, surv_children = best
        stats["max_len"] = max(stats["max_len"], cand["length"])
        if len(surv_children) == 0:
            stats["word_leaves"] += 1
            nid = len(nodes)
            nodes.append({"id": nid, "kind": "f8_leaf", "M": [list(r) for r in M_lat], "length": cand["length"], "type": cand["type"]})
            memo[M_lat] = nid
            return nid

        # Ramificar sobre los hijos únicos supervivientes (¡todos los demás d ∈ D producen hojas abelianas!)
        branches = []
        # Reservar lugar después de resolver hijos (DAG sin ciclos porque M_ch ⊋ M_lat)
        for M_ch, d_rep in surv_children.items():
            cid = solve(M_ch, depth + 1)
            if cid is None:
                return None
            branches.append({"d_rep": list(d_rep), "child_id": cid})

        stats["branches"] += 1
        nid = len(nodes)
        nodes.append({
            "id": nid,
            "kind": "branch",
            "M": [list(r) for r in M_lat],
            "length": cand["length"],
            "type": cand["type"],
            "n_D": len(cand["D"]),
            "n_surv_children": len(branches),
            "branches": branches,
        })
        memo[M_lat] = nid
        return nid

    root_id = solve(())
    dt = time.time() - t0
    print(f"  RESULTADO [{name}]: {'¡ÉXITO TOTAL (0 hojas full_rank)!' if root_id is not None else 'FALLÓ'}")
    print(f"  Nodos únicos = {len(nodes)} | stats = {stats} | tiempo = {dt:.2f}s")


def main():
    models = make_all_targets()
    solve_bloqueC_for("K5", models["K5"], order_sig=5)
    solve_bloqueC_for("K2,2,2", models["K2,2,2"], order_sig=6)


if __name__ == "__main__":
    main()
