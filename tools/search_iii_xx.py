"""
search_iii_xx.py — Search of proof trees for the bases C4^(2,1), K4 and Q3 (type III) and K5, K_{2,2,2} (type XX):
thetas, handcuff commutators, simple cycles and short collision sets.
"""

from __future__ import annotations
import itertools
import math
import random
import time
from collections import defaultdict, deque
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from lattices_y import (
    HNF,
    MultigraphModel,
    Vec,
    canon_vec,
    enumerate_closed_walks,
    enumerate_superlattices,
    find_best_word_for_M,
    find_valid_walk_for_M_dfs,
    hnf_add_vec,
    hnf_det,
    hnf_rows,
    prove_multigraph,
    vec_in_hnf,
)


def make_all_targets() -> Dict[str, MultigraphModel]:
    models: Dict[str, MultigraphModel] = {}
    # C4^{(2,1)}
    models["C4_(2,1)"] = MultigraphModel("C4_(2,1)", 4, [(0, 1), (0, 1), (1, 2), (2, 3), (2, 3), (3, 0)])
    # K4
    models["K4"] = MultigraphModel("K4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
    # Q3 (3-cubo)
    q3_edges = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < (u ^ bit)]
    models["Q3"] = MultigraphModel("Q3", 8, q3_edges)
    # K5
    models["K5"] = MultigraphModel("K5", 5, [(i, j) for i in range(5) for j in range(i + 1, 5)])
    # K_{2,2,2} (octaedro: 6 vértices, falta el emparejamiento (0,3),(1,4),(2,5))
    k222_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if (j - i) != 3]
    models["K2,2,2"] = MultigraphModel("K2,2,2", 6, k222_edges)
    return models


def reverse_steps(steps: Sequence[Tuple[int, int]]) -> List[Tuple[int, int]]:
    return [(eid, -d) for eid, d in reversed(steps)]


def find_theta_walks(model: MultigraphModel, p: int, q: int, r: int) -> List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]]:
    """
    Encuentra todas las (p, q, r)-thetas (3 caminos simples internamente disjuntos P, Q, R
    entre v y w de largos p, q, r) en `model` y construye la caminata homológicamente trivial
    W = P Q^{-1} R P^{-1} Q R^{-1} de largo 2(p+q+r) (Lema E).
    """
    # Enumerar caminos simples de longitud L entre cada par (v, w)
    lengths_needed = sorted({p, q, r})
    paths_by_pair_len: Dict[Tuple[int, int, int], List[Tuple[Tuple[Tuple[int, int], ...], FrozenSet[int]]]] = defaultdict(list)

    for v in range(model.n):
        for target_l in lengths_needed:
            vis = {v}
            cur_steps: List[Tuple[int, int]] = []

            def dfs(u: int, depth: int):
                if depth == target_l:
                    internal = frozenset(vis - {v, u})
                    paths_by_pair_len[(v, u, target_l)].append((tuple(cur_steps), internal))
                    return
                for nxt, eid, d in model.adj[u]:
                    if nxt in vis:
                        continue
                    vis.add(nxt)
                    cur_steps.append((eid, d))
                    dfs(nxt, depth + 1)
                    cur_steps.pop()
                    vis.remove(nxt)

            dfs(v, 0)

    out = []
    seen_sig = set()
    for v in range(model.n):
        for w in range(v + 1, model.n):
            Ps = paths_by_pair_len[(v, w, p)]
            Qs = paths_by_pair_len[(v, w, q)]
            Rs = paths_by_pair_len[(v, w, r)]
            for P_steps, P_int in Ps:
                for Q_steps, Q_int in Qs:
                    if P_int & Q_int:
                        continue
                    if p == 1 and q == 1 and P_steps == Q_steps:
                        continue
                    PQ_int = P_int | Q_int
                    for R_steps, R_int in Rs:
                        if PQ_int & R_int:
                            continue
                        if (p == 1 and r == 1 and P_steps == R_steps) or (q == 1 and r == 1 and Q_steps == R_steps):
                            continue
                        # Construir W = P Q^{-1} R P^{-1} Q R^{-1}
                        W = list(P_steps) + reverse_steps(Q_steps) + list(R_steps) + reverse_steps(P_steps) + list(Q_steps) + reverse_steps(R_steps)
                        res = model.analyze_walk(v, W)
                        if res is not None:
                            fw, D = res
                            assert all(c == 0 for c in fw), "Theta walk debe ser homológicamente trivial!"
                            sig = (canon_vec(fw), D)
                            if sig not in seen_sig:
                                seen_sig.add(sig)
                                out.append((v, tuple(W), fw, D))
    return out


def find_handcuff_commutator_walks(model: MultigraphModel, c1_len: int, c2_len: int, b_len: int) -> List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]]:
    """
    Construye caminatas conmutador C1 B C2 B^{-1} C1^{-1} B C2^{-1} B^{-1} de largo 2(c1+c2+2b)
    (útil cuando 2(c1+c2+2b) = 8 o 16, p.ej. c1=c2=2, b=2 -> 16; c1=c2=4, b=0 -> 16; c1=3, c2=3, b=1 -> 16!).
    """
    # Enumerar ciclos simples desde cada vértice v
    cycles_at: Dict[Tuple[int, int], List[Tuple[Tuple[Tuple[int, int], ...], FrozenSet[int]]]] = defaultdict(list)
    for clen in {c1_len, c2_len}:
        for v in range(model.n):
            vis = {v}
            steps: List[Tuple[int, int]] = []
            def dfs_c(u: int, depth: int, last_e: int, last_d: int):
                if depth == clen - 1:
                    for nxt, eid, d in model.adj[u]:
                        if nxt == v and not (eid == last_e and d == -last_d):
                            if steps and eid == steps[0][0] and d == -steps[0][1]:
                                continue
                            steps.append((eid, d))
                            cycles_at[(v, clen)].append((tuple(steps), frozenset(vis - {v})))
                            steps.pop()
                    return
                for nxt, eid, d in model.adj[u]:
                    if nxt in vis:
                        continue
                    vis.add(nxt)
                    steps.append((eid, d))
                    dfs_c(nxt, depth + 1, eid, d)
                    steps.pop()
                    vis.remove(nxt)
            dfs_c(v, 0, -1, 0)

    out = []
    seen_sig = set()
    if b_len == 0:
        for v in range(model.n):
            for c1, int1 in cycles_at[(v, c1_len)]:
                for c2, int2 in cycles_at[(v, c2_len)]:
                    if int1 & int2:
                        continue
                    W = list(c1) + list(c2) + reverse_steps(c1) + reverse_steps(c2)
                    res = model.analyze_walk(v, W)
                    if res is not None:
                        fw, D = res
                        sig = (canon_vec(fw), D)
                        if sig not in seen_sig:
                            seen_sig.add(sig)
                            out.append((v, tuple(W), fw, D))
    else:
        # Caminos simples B de largo b_len entre v1 y v2
        for v1 in range(model.n):
            vis = {v1}
            bsteps: List[Tuple[int, int]] = []
            def dfs_b(u: int, depth: int):
                if depth == b_len:
                    v2 = u
                    b_int = frozenset(vis - {v1, v2})
                    for c1, int1 in cycles_at[(v1, c1_len)]:
                        if (int1 & vis):
                            continue
                        for c2, int2 in cycles_at[(v2, c2_len)]:
                            if (int2 & vis) or (int1 & int2):
                                continue
                            W = (list(c1) + list(bsteps) + list(c2) + reverse_steps(bsteps) +
                                 reverse_steps(c1) + list(bsteps) + reverse_steps(c2) + reverse_steps(bsteps))
                            res = model.analyze_walk(v1, W)
                            if res is not None:
                                fw, D = res
                                sig = (canon_vec(fw), D)
                                if sig not in seen_sig:
                                    seen_sig.add(sig)
                                    out.append((v1, tuple(W), fw, D))
                    return
                for nxt, eid, d in model.adj[u]:
                    if nxt in vis:
                        continue
                    vis.add(nxt)
                    bsteps.append((eid, d))
                    dfs_b(nxt, depth + 1)
                    bsteps.pop()
                    vis.remove(nxt)
            dfs_b(v1, 0)
    return out


def find_simple_cycles_in_Y(model: MultigraphModel, length: int) -> List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]]:
    """Encuentra todos los ciclos simples en Y de largo `length` (¡tienen D(w) = ∅!)."""
    out = []
    seen_sig = set()
    for start_v in range(model.n):
        vis = {start_v}
        steps: List[Tuple[int, int]] = []

        def dfs(u: int, depth: int, last_e: int, last_d: int):
            if depth == length - 1:
                for nxt, eid, d in model.adj[u]:
                    if nxt == start_v and not (eid == last_e and d == -last_d):
                        if steps and eid == steps[0][0] and d == -steps[0][1]:
                            continue
                        steps.append((eid, d))
                        res = model.analyze_walk(start_v, steps)
                        if res is not None:
                            fw, D = res
                            assert len(D) == 0, "Ciclo simple en Y debe tener D = ∅!"
                            sig = (canon_vec(fw), D)
                            if sig not in seen_sig:
                                seen_sig.add(sig)
                                out.append((start_v, tuple(steps), fw, D))
                        steps.pop()
                return
            for nxt, eid, d in model.adj[u]:
                if nxt in vis:
                    continue
                vis.add(nxt)
                steps.append((eid, d))
                dfs(nxt, depth + 1, eid, d)
                steps.pop()
                vis.remove(nxt)

        dfs(start_v, 0, -1, 0)
    return out


def find_small_D_walks(model: MultigraphModel, length: int, max_D: int = 4, limit: int = 5000) -> List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]]:
    """
    Busca caminatas cerradas de largo `length` con |D(w)| <= max_D (y también homológicas con D pequeño).
    """
    out = []
    seen_sig = set()
    for v in range(model.n):
        ws = enumerate_closed_walks(model, length, start_v=v, limit=limit, only_homological=False)
        for w in ws:
            if len(w[3]) <= max_D:
                sig = (canon_vec(w[2]), w[3])
                if sig not in seen_sig:
                    seen_sig.add(sig)
                    out.append(w)
    return out


def test_Q3(model: MultigraphModel):
    print("\n" + "=" * 72)
    print(f"ATAQUE DIRECTO A Q3 (|V|={model.n}, |E|={model.m}, beta={model.beta})")
    print("=" * 72)
    pool = []
    seen = set()

    def add(ws, label):
        c0 = len(pool)
        for w in ws:
            sig = (canon_vec(w[2]), w[3])
            if sig not in seen:
                seen.add(sig)
                pool.append(w)
        print(f"  + {label}: +{len(pool) - c0} palabras (total {len(pool)})")

    # 1. Todos los C4 simples en Q3 (6 caras -> D = ∅!)
    add(find_simple_cycles_in_Y(model, 4), "C4 simples en Q3 (D=∅)")
    # 2. Todos los C8 simples (hamiltonianos) en Q3 (D = ∅!)
    add(find_simple_cycles_in_Y(model, 8), "C8 simples hamiltonianos en Q3 (D=∅)")
    # 3. Todas las caminatas C8 con repetición (ej. F^2 cuando 2F=0 -> |D| pequeño!)
    c8_all = []
    for v in range(model.n):
        c8_all.extend(enumerate_closed_walks(model, 8, start_v=v, limit=5000))
    add(c8_all, "C8 generales en Q3")
    # 4. Todas las (2,2,4)-thetas en Q3 (largo 16, f=0, |D|=3 con 1 cara C4!)
    add(find_theta_walks(model, 2, 2, 4), "(2,2,4)-thetas C16 en Q3 (f=0, |D|=3)")
    # 5. También (1,3,4)-thetas en Q3 (2(1+3+4)=16, f=0, |D|=3!)
    add(find_theta_walks(model, 1, 3, 4), "(1,3,4)-thetas C16 en Q3 (f=0, |D|=3)")
    # 6. También figure-eights / handcuffs de largo 16? En Q3 cúbico no hay figure-eights, pero sí:
    #    C4 + B(0)? No. C3? No (bipartito).
    #    ¿Qué pasa con C16 homológicas desde vértice 0? Agreguemos unas cuantas de bajo |D| por si acaso!
    c16_hom = enumerate_closed_walks(model, 16, start_v=0, limit=500, only_homological=True)
    add(c16_hom, "C16 homológicas extra en Q3")

    pool.sort(key=lambda w: (len(w[3]), len(w[1])))
    stats = prove_multigraph(model, pool, max_leaf_det=256, max_nodes=10000, verbose=True)
    return stats


def test_K5(model: MultigraphModel):
    print("\n" + "=" * 72)
    print(f"ATAQUE DIRECTO A K5 (|V|={model.n}, |E|={model.m}, beta={model.beta})")
    print("=" * 72)
    pool = []
    seen = set()

    def add(ws, label):
        c0 = len(pool)
        for w in ws:
            sig = (canon_vec(w[2]), w[3])
            if sig not in seen:
                seen.add(sig)
                pool.append(w)
        print(f"  + {label}: +{len(pool) - c0} palabras (total {len(pool)})")

    add(find_simple_cycles_in_Y(model, 4), "C4 simples en K5 (D=∅)")
    # En K5, ¿existen (1,1,2)-thetas? No (simple). ¿(1,2,1)? No. ¿(1,3,4)? Necesita 7 vértices.
    # ¡Pero hay caminatas C8 con solo 3 vértices repetidos (p.ej. dos C4 compartiendo 1 o 2 vértices)!
    c8_all = []
    for v in range(model.n):
        c8_all.extend(enumerate_closed_walks(model, 8, start_v=v, limit=5000))
    add(c8_all, "C8 generales en K5")
    # C16 homológicas
    c16_hom = enumerate_closed_walks(model, 16, start_v=0, limit=800, only_homological=True)
    add(c16_hom, "C16 homológicas en K5")

    pool.sort(key=lambda w: (len(w[3]), len(w[1])))
    try:
        stats = prove_multigraph(model, pool, max_leaf_det=128, max_nodes=3000, verbose=True)
        return stats
    except Exception as e:
        print(f"  [Info K5]: {e}")
        return None


def test_K222(model: MultigraphModel):
    print("\n" + "=" * 72)
    print(f"ATAQUE DIRECTO A K2,2,2 (|V|={model.n}, |E|={model.m}, beta={model.beta})")
    print("=" * 72)
    pool = []
    seen = set()

    def add(ws, label):
        c0 = len(pool)
        for w in ws:
            sig = (canon_vec(w[2]), w[3])
            if sig not in seen:
                seen.add(sig)
                pool.append(w)
        print(f"  + {label}: +{len(pool) - c0} palabras (total {len(pool)})")

    add(find_simple_cycles_in_Y(model, 4), "C4 simples en K2,2,2 (D=∅)")
    # ¿Thetas (1,2,5)? No (6 vértices). ¿(1,2,3)? 2(6)=12. ¿(1,3,4)? 7 vértices.
    # ¡Pero en K2,2,2 (6 vértices) hay esposas C3 - B(1) - C3? 3+3=6 vértices, b=1 -> largo 2(3+3+2)=16!!
    add(find_handcuff_commutator_walks(model, 3, 3, 1), "esposas (C3, B1, C3) C16 en K2,2,2 (f=0)")
    c8_all = []
    for v in range(model.n):
        c8_all.extend(enumerate_closed_walks(model, 8, start_v=v, limit=3000))
    add(c8_all, "C8 generales en K2,2,2")
    c16_hom = enumerate_closed_walks(model, 16, start_v=0, limit=500, only_homological=True)
    add(c16_hom, "C16 homológicas en K2,2,2")

    pool.sort(key=lambda w: (len(w[3]), len(w[1])))
    try:
        stats = prove_multigraph(model, pool, max_leaf_det=128, max_nodes=3000, verbose=True)
        return stats
    except Exception as e:
        print(f"  [Info K2,2,2]: {e}")
        return None


def test_c4_k4_without_c16(models):
    print("\n" + "=" * 72)
    print("PREGUNTA: ¿Bastan C4 y C8 (sin C16) para C4^(2,1) o K4?")
    print("=" * 72)
    for name in ("C4_(2,1)", "K4"):
        m = models[name]
        pool = []
        seen = set()
        for l in (4, 8):
            for v in range(m.n):
                for w in enumerate_closed_walks(m, l, start_v=v, limit=20000):
                    sig = (canon_vec(w[2]), w[3])
                    if sig not in seen:
                        seen.add(sig)
                        pool.append(w)
        pool.sort(key=lambda w: (len(w[3]), len(w[1])))
        # Probar sin on-the-fly C16: primero ver si hay alguna palabra con f=0 de largo 8
        hom8 = [w for w in pool if all(c == 0 for c in w[2])]
        print(f"  {name}: palabras C8 con f=0: {len(hom8)}")
        if hom8:
            try:
                prove_multigraph(m, pool, max_leaf_det=64, max_nodes=2000, verbose=True)
            except Exception as e:
                print(f"  {name} sin C16: {e}")


if __name__ == "__main__":
    models = make_all_targets()
    test_c4_k4_without_c16(models)
    test_Q3(models["Q3"])
    test_K5(models["K5"])
    test_K222(models["K2,2,2"])
