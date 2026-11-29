"""
audit_theorem_q.py — Independent audit (SymPy and networkx) of the tree certificates of the five cubic IT bases of the list Y
(P3, K_{3,3}, M8, P5, M10): homology basis, words, collision sets and the tree structure.
"""

from __future__ import annotations
import itertools
import json
import os
import random
import time
from collections import defaultdict, deque
from typing import Any, Dict, List, Sequence, Set, Tuple

import networkx as nx
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

from explore_y import make_Y_multigraphs


# ==============================================================================
# 1. Álgebra entera exacta vía SymPy (100% independiente de lattices_y)
# ==============================================================================

def sp_basis_rows(rows: Sequence[Sequence[int]], beta: int) -> List[List[int]]:
    """Base entera (filas linealmente independientes) del Z-span de `rows` en Z^beta."""
    nz = [list(r) for r in rows if any(c != 0 for c in r)]
    if not nz:
        return []
    H = hermite_normal_form(sp.Matrix(nz).T, check_rank=False)
    return [[int(H[i, j]) for i in range(beta)] for j in range(H.cols)]


def sp_in_span(vec: Sequence[int], basis_rows: Sequence[Sequence[int]], beta: int) -> bool:
    """Comprueba exactamente si vec ∈ Z-span(basis_rows) (basis_rows deben ser L.I.)."""
    if all(c == 0 for c in vec):
        return True
    if not basis_rows:
        return False
    M_mat = sp.Matrix(basis_rows)
    assert M_mat.rank() == M_mat.rows, "Filas de M no son linealmente independientes!"
    v_col = sp.Matrix(vec)
    try:
        sol, params = M_mat.T.gauss_jordan_solve(v_col)
    except ValueError:
        return False
    assert len(params) == 0
    if M_mat.T * sol != v_col:
        return False
    return all(val.is_integer for val in sol)


def sp_is_sublattice(M_small: Sequence[Sequence[int]], M_big_basis: Sequence[Sequence[int]], beta: int) -> bool:
    return all(sp_in_span(r, M_big_basis, beta) for r in M_small)


def canon_sign(v: Sequence[int]) -> Tuple[int, ...]:
    for c in v:
        if c < 0:
            return tuple(-x for x in v)
        if c > 0:
            return tuple(v)
    return tuple(v)


# ==============================================================================
# 2. Verificación de isomorfismo del grafo y base unimodular de H_1(Y; Z)
# ==============================================================================

def to_nx_multigraph(n: int, edges: Sequence[Sequence[int]]) -> nx.MultiGraph:
    G = nx.MultiGraph()
    G.add_nodes_from(range(n))
    for u, v in edges:
        G.add_edge(int(u), int(v))
    return G


def verify_homology_basis(n: int, edges: Sequence[Sequence[int]], edge_vec: Sequence[Sequence[int]], beta: int):
    """
    Construye un árbol generador propio T del grafo (n, edges), calcula los beta ciclos
    fundamentales c_0..c_{beta-1} ∈ H_1(Y; Z), aplica `edge_vec` a cada ciclo fundamental
    para obtener una matriz B (beta x beta), y exige |det(B)| = 1!
    También devuelve (tree_adj, cotree_edges, B_inv) para mapear cualquier asignación de voltajes
    SIN normalizar a coordenadas exactas en Z^beta del certificado!
    """
    m = len(edges)
    assert m - n + 1 == beta, f"beta inconsistente: {m} - {n} + 1 != {beta}"
    assert len(edge_vec) == m
    for ev in edge_vec:
        assert len(ev) == beta

    adj = [[] for _ in range(n)]
    for eid, (u, v) in enumerate(edges):
        assert 0 <= u < n and 0 <= v < n and u != v, f"Arista inválida o lazo: {(u, v)}"
        adj[u].append((v, eid, 1))
        adj[v].append((u, eid, -1))

    # Árbol generador propio por BFS desde 0
    parent: Dict[int, Optional[Tuple[int, int, int]]] = {0: None}
    q = deque([0])
    tree_eids: Set[int] = set()
    tree_adj = [[] for _ in range(n)]
    while q:
        u = q.popleft()
        for v, eid, d in adj[u]:
            if v not in parent:
                parent[v] = (u, eid, d)  # arista de u -> v en dirección d
                tree_eids.add(eid)
                tree_adj[u].append((v, eid, d))
                tree_adj[v].append((u, eid, -d))
                q.append(v)
    assert len(parent) == n, "El grafo NO es conexo!"
    assert len(tree_eids) == n - 1

    # Potencial de cada vértice en el árbol propio usando edge_vec:
    # phi_ev[v] = suma de edge_vec a lo largo del camino en T de 0 a v
    phi_ev: Dict[int, List[int]] = {0: [0] * beta}
    stack = [0]
    while stack:
        u = stack.pop()
        for v, eid, d in tree_adj[u]:
            if v not in phi_ev:
                ev = edge_vec[eid]
                phi_ev[v] = [phi_ev[u][k] + d * ev[k] for k in range(beta)]
                stack.append(v)

    # Cada co-arista e = (u -> v) define un ciclo fundamental: camino_T(0->u) + e + camino_T(v->0)
    # Su imagen bajo edge_vec es: phi_ev[u] + edge_vec[e] - phi_ev[v] ∈ Z^beta
    cotree_eids = [eid for eid in range(m) if eid not in tree_eids]
    assert len(cotree_eids) == beta
    B_rows = []
    for eid in cotree_eids:
        u, v = edges[eid]
        ev = edge_vec[eid]
        c_img = [phi_ev[u][k] + ev[k] - phi_ev[v][k] for k in range(beta)]
        B_rows.append(c_img)

    B = sp.Matrix(B_rows)  # fila j = imagen del j-ésimo ciclo fundamental en coordenadas del cert
    det_B = int(B.det())
    assert abs(det_B) == 1, f"¡edge_vec NO induce un isomorfismo H_1(Y;Z)->Z^beta! det={det_B}"
    B_inv = B.inv()  # matriz entera (porque |det(B)|=1): mapea coords cert -> combinación de ciclos fund.
    # Verificación explícita de integralidad
    for i in range(beta):
        for j in range(beta):
            assert B_inv[i, j].is_integer
    B_inv_int = [[int(B_inv[i, j]) for j in range(beta)] for i in range(beta)]
    return tree_adj, cotree_eids, B_inv_int


# ==============================================================================
# 3. Verificación completa del certificado JSON
# ==============================================================================

def verify_walk_strict(g: Dict[str, Any], start_v: int, steps: Sequence[Sequence[int]]) -> Tuple[List[int], Set[Tuple[int, ...]], List[Tuple[int, Tuple[int, ...]]]]:
    edges = g["edges"]
    edge_vec = g["edge_vec"]
    beta = g["beta"]
    L = len(steps)
    assert L >= 4 and (L & (L - 1)) == 0, f"Largo {L} no es potencia de 2 >= 4!"

    # Sin backtracking en NINGUNA posición, incluida la unión cíclica (L-1 -> 0)
    for i in range(L):
        e1, d1 = steps[i]
        e2, d2 = steps[(i + 1) % L]
        assert 0 <= e1 < len(edges), f"eid fuera de rango: {e1}"
        assert d1 in (1, -1), f"dir inválida: {d1}"
        assert not (e1 == e2 and d1 == -d2), f"¡BACKTRACKING detectado en paso {i} -> {(i+1)%L}: {(e1,d1)} y {(e2,d2)}!"

    cur_v = start_v
    cur_x = [0] * beta
    visits: Dict[int, List[Tuple[int, ...]]] = defaultdict(list)
    trace: List[Tuple[int, Tuple[int, ...]]] = []
    for step_idx, (eid, d) in enumerate(steps):
        tx = tuple(cur_x)
        visits[cur_v].append(tx)
        trace.append((cur_v, tx))
        u, w = edges[eid]
        ev = edge_vec[eid]
        if d == 1:
            assert cur_v == u, f"Paso {step_idx}: arista {eid}=({u},{w}) dir +1 desde {cur_v}"
            cur_v = w
            cur_x = [cur_x[k] + ev[k] for k in range(beta)]
        else:
            assert cur_v == w, f"Paso {step_idx}: arista {eid}=({u},{w}) dir -1 desde {cur_v}"
            cur_v = u
            cur_x = [cur_x[k] - ev[k] for k in range(beta)]
    assert cur_v == start_v, f"La caminata no cierra en start_v={start_v} (termina en {cur_v})"

    D: Set[Tuple[int, ...]] = set()
    for v, xs in visits.items():
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                diff = tuple(xs[i][k] - xs[j][k] for k in range(beta))
                assert any(c != 0 for c in diff), f"¡Autointersección en el cubrimiento universal sobre vértice {v}!"
                D.add(canon_sign(diff))
    return cur_x, D, trace


def audit_certificate(cert: Dict[str, Any], expected_graph_nx: nx.MultiGraph = None, inspect_len32: bool = False) -> Dict[str, Any]:
    g = cert["graph"]
    n = g["n"]
    edges = g["edges"]
    beta = g["beta"]
    edge_vec = g["edge_vec"]

    # 1. Isomorfismo del grafo
    if expected_graph_nx is not None:
        G_cert = to_nx_multigraph(n, edges)
        assert nx.is_isomorphic(G_cert, expected_graph_nx), \
            f"¡El grafo en el certificado ({g['name']}) NO es isomorfo al grafo esperado!"

    # 2. Base exacta de H_1(Y; Z)
    tree_adj, cotree_eids, B_inv_int = verify_homology_basis(n, edges, edge_vec, beta)

    # 3. F_simple exacto
    by_pair = defaultdict(list)
    for eid, (u, v) in enumerate(edges):
        if u < v:
            by_pair[(u, v)].append((eid, 1))
        else:
            by_pair[(v, u)].append((eid, -1))
    real_F: Set[Tuple[int, ...]] = set()
    for lst in by_pair.values():
        for i in range(len(lst)):
            e1, s1 = lst[i]
            for j in range(i + 1, len(lst)):
                e2, s2 = lst[j]
                diff = [s1 * edge_vec[e1][k] - s2 * edge_vec[e2][k] for k in range(beta)]
                real_F.add(canon_sign(diff))
    F_cert = {canon_sign(v) for v in g["F_simple"]}
    assert F_cert == real_F, f"F_simple discrepa: cert={F_cert} vs real={real_F}"

    # 4. Verificación completa del DAG de nodos
    nodes = {nd["id"]: nd for nd in cert["nodes"]}
    assert cert["root_id"] in nodes
    root = nodes[cert["root_id"]]
    assert sp_basis_rows(root["M"], beta) == [], f"Raíz no es M={{0}}: {root['M']}"

    state: Dict[int, int] = {}
    counts = {
        "visited_nodes": 0,
        "branch": 0,
        "word_leaf": 0,
        "simplicity": 0,
        "full_rank": 0,
        "strict_subsumptions": 0,
        "exact_child_eq": 0,
        "word_lengths": defaultdict(int),
        "len32_nodes": [],
    }

    def check_node(nid: int):
        st = state.get(nid, 0)
        if st == 2:
            return
        assert st == 0, f"¡CICLO detectado en el DAG de prueba en nodo {nid}!"
        state[nid] = 1
        nd = nodes[nid]
        M = [r for r in nd["M"] if any(c != 0 for c in r)]
        # Verificar filas no nulas L.I. de M
        M_basis = sp_basis_rows(M, beta)
        assert len(M_basis) == len(M), f"Nodo {nid}: filas de M dependientes!"
        kind = nd["kind"]
        counts["visited_nodes"] += 1

        if kind == "simplicity":
            counts["simplicity"] += 1
            fv = canon_sign(nd["forbidden_vec"])
            assert fv in real_F, f"Nodo {nid}: forbidden_vec {fv} no está en F_simple"
            assert sp_in_span(fv, M_basis, beta), f"Nodo {nid}: forbidden_vec no está en M!"

        elif kind == "word_leaf":
            counts["word_leaf"] += 1
            fw, D, trace = verify_walk_strict(g, nd["start_v"], nd["steps"])
            L = len(nd["steps"])
            counts["word_lengths"][L] += 1
            if L >= 32:
                counts["len32_nodes"].append((nid, kind, L, M, fw, sorted(D), trace))
            assert sp_in_span(fw, M_basis, beta), f"Nodo {nid}: f(w)={fw} ∉ M!"
            for d in D:
                assert not sp_in_span(d, M_basis, beta), f"Nodo {nid}: d={d} ∈ M!"
                basis_md = sp_basis_rows(list(M) + [list(d)], beta)
                assert any(sp_in_span(fv, basis_md, beta) for fv in real_F), \
                    f"Nodo {nid}: word_leaf pero d={d} NO produce ningún f ∈ F_simple!"

        elif kind == "branch":
            counts["branch"] += 1
            fw, D, trace = verify_walk_strict(g, nd["start_v"], nd["steps"])
            L = len(nd["steps"])
            counts["word_lengths"][L] += 1
            if L >= 32:
                counts["len32_nodes"].append((nid, kind, L, M, fw, sorted(D), trace))
            assert sp_in_span(fw, M_basis, beta), f"Nodo {nid}: f(w)={fw} ∉ M!"
            for d in D:
                assert not sp_in_span(d, M_basis, beta), f"Nodo {nid}: d={d} ∈ M!"
            # Verificar cada rama listada (M_child ⊆ M + Z·br["d"]) y visitar sus hijos
            child_bases = []
            for br in nd["branches"]:
                d_br = canon_sign(br["d"])
                cid = br["child_id"]
                assert cid in nodes, f"Nodo {nid}: child_id {cid} inexistente!"
                M_child = [r for r in nodes[cid]["M"] if any(c != 0 for c in r)]
                basis_md_br = sp_basis_rows(list(M) + [list(d_br)], beta)
                assert sp_is_sublattice(M_child, basis_md_br, beta), \
                    f"Nodo {nid}: M_child NO está contenido en M + Z·{d_br}!"
                child_bases.append((cid, M_child, sp_basis_rows(M_child, beta)))
                check_node(cid)
            # EXIGENCIA RIGUROSA: para TODO d ∈ D(w) debe existir algún hijo cid con M_child ⊆ M + Z·d!
            for d in D:
                basis_md = sp_basis_rows(list(M) + [list(d)], beta)
                matched = False
                for cid, M_child, M_child_basis in child_bases:
                    if sp_is_sublattice(M_child, basis_md, beta):
                        matched = True
                        if sp_is_sublattice(basis_md, M_child_basis, beta):
                            counts["exact_child_eq"] += 1
                        else:
                            counts["strict_subsumptions"] += 1
                        break
                assert matched, f"Nodo {nid}: d={d} ∈ D(w) NO está cubierto por ningún hijo M_child ⊆ M + Z·d!"

        elif kind == "full_rank":
            counts["full_rank"] += 1
            assert len(M) == beta
            det_M = abs(int(sp.Matrix(M).det()))
            assert det_M > 0
            raise AssertionError(f"Se esperaba 0 hojas de rango completo en Q (nodo {nid} tiene full_rank det={det_M})")

        else:
            raise AssertionError(f"Tipo de nodo desconocido: {kind}")

        state[nid] = 2

    check_node(cert["root_id"])

    if inspect_len32 and counts["len32_nodes"]:
        for (nid, kind, L, M, fw, D_list, trace) in counts["len32_nodes"]:
            print(f"    [Inspección detallada nodo {nid}, kind={kind}, largo={L}]:")
            print(f"      M = {M}, f(w) = {fw}, |D(w)| = {len(D_list)}")
            v_seq = [v for v, _ in trace] + [trace[0][0]]
            print(f"      Secuencia de vértices ({L} pasos): {'-'.join(map(str, v_seq))}")
            # Comprobar por segunda vez que ningún paso i->i+1->i+2 retrocede vértice (en grafo simple!)
            if not real_F:
                for i in range(L):
                    assert v_seq[i] != v_seq[(i + 2) % L], f"Retroceso de vértices en {i}!"
                print(f"      Chequeo grafo simple v[i] != v[i+2] (cíclico): 32/32 OK!")

    return {
        "tree_adj": tree_adj,
        "cotree_eids": cotree_eids,
        "B_inv_int": B_inv_int,
        "counts": counts,
    }


# ==============================================================================
# 4. Monte Carlo sin normalizar sobre el grafo derivado REAL (2 000 por grafo)
# ==============================================================================

def stress_test_unnormalized(cert: Dict[str, Any], hom_info: Dict[str, Any], n_trials: int = 2000, seed: int = 777) -> Dict[int, int]:
    """
    Asigna voltajes COMPLETAMENTE AL AZAR a TODAS las aristas de Y en un grupo abeliano A,
    calcula los voltajes de los ciclos fundamentales en nuestro propio árbol generador T,
    los convierte a las coordenadas del certificado mediante B_inv (unimodular),
    navega el árbol JSON hasta una palabra w, y traza w en el grafo derivado
    REAL SIN NORMALIZAR comprobando que los L vértices y L aristas son distintos y válidos.
    """
    rng = random.Random(seed)
    g = cert["graph"]
    n = g["n"]
    edges = g["edges"]
    m = len(edges)
    beta = g["beta"]
    nodes = {nd["id"]: nd for nd in cert["nodes"]}

    tree_adj = hom_info["tree_adj"]
    cotree_eids = hom_info["cotree_eids"]
    B_inv = hom_info["B_inv_int"]  # B_inv[i][j]: coef del ciclo fund j para el vector base i del cert?
    # Verificar dirección de B:
    # B tiene filas B[j] = imagen del j-ésimo ciclo fundamental c_j en Z^beta del certificado.
    # Es decir, si u_0..u_{beta-1} ∈ A son los valores de los generadores estándar del certificado,
    # entonces el voltaje del ciclo fundamental c_j es: volt(c_j) = sum_k B[j][k] * u_k.
    # En forma matricial: volt_c = B * u  =>  u = B^{-1} * volt_c!
    # Comprobemos: u_i = sum_j B_inv[i][j] * volt(c_j)!

    by_pair = defaultdict(list)
    for eid, (u, v) in enumerate(edges):
        by_pair[(min(u, v), max(u, v))].append((eid, 1 if u < v else -1))

    abelian_shapes = [
        (2,), (3,), (4,), (5,), (6,), (7,), (8,), (9,), (10,), (11,), (12,), (13,), (15,), (17,), (19,), (23,),
        (2, 2), (2, 4), (2, 6), (3, 3), (3, 6), (4, 4), (5, 5),
        (2, 2, 2), (2, 2, 4), (2, 3, 6), (3, 3, 3), (2, 2, 2, 2), (2, 4, 8), (3, 5, 15),
    ]

    hist: Dict[int, int] = defaultdict(int)
    done = 0
    while done < n_trials:
        invs = rng.choice(abelian_shapes)
        r = len(invs)
        zero = (0,) * r

        def add_A(x, y): return tuple((x[i] + y[i]) % invs[i] for i in range(r))
        def sub_A(x, y): return tuple((x[i] - y[i]) % invs[i] for i in range(r))

        alpha = [tuple(rng.randrange(d) for d in invs) for _ in range(m)]

        # Comprobar simplicidad del grafo derivado real
        ok_simple = True
        for lst in by_pair.values():
            if len(lst) > 1:
                vals = set()
                for eid, sgn in lst:
                    val = alpha[eid] if sgn == 1 else sub_A(zero, alpha[eid])
                    if val in vals:
                        ok_simple = False
                        break
                    vals.add(val)
            if not ok_simple:
                break
        if not ok_simple:
            continue

        # Potenciales en nuestro árbol generador T
        phi: Dict[int, Tuple[int, ...]] = {0: zero}
        stack = [0]
        while stack:
            u = stack.pop()
            for v, eid, d in tree_adj[u]:
                if v not in phi:
                    phi[v] = add_A(phi[u], alpha[eid]) if d == 1 else sub_A(phi[u], alpha[eid])
                    stack.append(v)

        # Voltajes de los ciclos fundamentales c_0..c_{beta-1}
        volt_c = []
        for eid in cotree_eids:
            u, v = edges[eid]
            volt_c.append(sub_A(add_A(phi[u], alpha[eid]), phi[v]))

        # Coordenadas del certificado u = B^{-1} * volt_c
        u_vecs = []
        for i in range(beta):
            acc = [0] * r
            for j in range(beta):
                coef = B_inv[i][j]
                if coef != 0:
                    vj = volt_c[j]
                    for t in range(r):
                        acc[t] = (acc[t] + coef * vj[t]) % invs[t]
            u_vecs.append(tuple(acc))

        def eval_vec(v_int: Sequence[int]) -> Tuple[int, ...]:
            acc = [0] * r
            for c, uv in zip(v_int, u_vecs):
                if c != 0:
                    for t in range(r):
                        acc[t] = (acc[t] + c * uv[t]) % invs[t]
            return tuple(acc)

        # Navegar el certificado JSON
        cur_id = cert["root_id"]
        chosen = None
        hops = 0
        while True:
            hops += 1
            assert hops <= len(nodes) + 2, "Bucle infinito navegando certificado!"
            nd = nodes[cur_id]
            k = nd["kind"]
            if k == "word_leaf":
                chosen = (nd["start_v"], nd["steps"])
                break
            elif k == "branch":
                nxt = None
                for br in nd["branches"]:
                    cid = br["child_id"]
                    M_ch = [row for row in nodes[cid]["M"] if any(c != 0 for c in row)]
                    if all(eval_vec(row) == zero for row in M_ch):
                        nxt = cid
                        break
                if nxt is None:
                    chosen = (nd["start_v"], nd["steps"])
                    break
                cur_id = nxt
            else:
                raise AssertionError(f"Nodo inesperado {k} en cubrimiento simple!")

        # Trazar la palabra elegida DIRECTAMENTE en el grafo derivado SIN NORMALIZAR!
        sv, steps = chosen
        cur_v = sv
        cur_a = zero
        seen_v = set()
        seen_e = set()
        L = len(steps)
        for eid, d in steps:
            st = (cur_v, cur_a)
            assert st not in seen_v, f"¡Vértice repetido {st} en ciclo real!"
            seen_v.add(st)
            u, w = edges[eid]
            av = alpha[eid]
            if d == 1:
                assert cur_v == u
                nv = w
                na = add_A(cur_a, av)
            else:
                assert cur_v == w
                nv = u
                na = sub_A(cur_a, av)
            ek = (min(st, (nv, na)), max(st, (nv, na)))
            assert ek not in seen_e, f"¡Arista repetida {ek} en ciclo real!"
            seen_e.add(ek)
            cur_v, cur_a = nv, na
        assert cur_v == sv and cur_a == zero and len(seen_v) == L and len(seen_e) == L, \
            "¡La caminata NO cerró como ciclo simple real!"
        hist[L] += 1
        done += 1

    return dict(sorted(hist.items()))


# ==============================================================================
# 5. Prueba de mutaciones sobre nuestro propio auditor
# ==============================================================================

def run_mutation_tests(cert_orig: Dict[str, Any]):
    import copy

    def expect_fail(mutated: Dict[str, Any], label: str):
        try:
            audit_certificate(mutated)
        except AssertionError:
            return
        raise RuntimeError(f"¡El auditor NO detectó la mutación '{label}'!")

    # Mutación 1: quitar una rama de un nodo branch
    c1 = copy.deepcopy(cert_orig)
    br_node = next(nd for nd in c1["nodes"] if nd["kind"] == "branch")
    br_node["branches"].pop()
    expect_fail(c1, "rama quitada")

    # Mutación 2: invertir un paso de una caminata
    c2 = copy.deepcopy(cert_orig)
    nd2 = next(nd for nd in c2["nodes"] if nd["kind"] == "branch")
    nd2["steps"][0][1] *= -1
    expect_fail(c2, "paso invertido")

    # Mutación 3: degradar un nodo branch a word_leaf
    c3 = copy.deepcopy(cert_orig)
    nd3 = next(nd for nd in c3["nodes"] if nd["kind"] == "branch")
    nd3["kind"] = "word_leaf"
    expect_fail(c3, "branch convertido en word_leaf")

    # Mutación 4: romper base de homología (poner edge_vec de una co-arista en 0)
    c4 = copy.deepcopy(cert_orig)
    idx_nz = next(i for i, ev in enumerate(c4["graph"]["edge_vec"]) if any(x != 0 for x in ev))
    c4["graph"]["edge_vec"][idx_nz] = [0] * c4["graph"]["beta"]
    expect_fail(c4, "base homología corrupta")

    # Mutación 5: hijo cuyo M_child no está en M + Z·d (poner vector arbitrario en M_child)
    c5 = copy.deepcopy(cert_orig)
    nd5 = next(nd for nd in c5["nodes"] if nd["kind"] == "branch")
    cid5 = nd5["branches"][0]["child_id"]
    ch5 = next(nd for nd in c5["nodes"] if nd["id"] == cid5)
    ch5["M"] = [[1 if j == 0 else 0 for j in range(c5["graph"]["beta"])]]
    # Solo asegurar que e0 no esté ya en M + Z·d; usar 7*e0 o un vector seguro
    ch5["M"] = [[13 if j == 0 else 17 if j == 1 else 0 for j in range(c5["graph"]["beta"])]]
    expect_fail(c5, "M_child fuera de M + Zd")

    print("  [Mutaciones auditor OK] Las 5 mutaciones adversarias fueron rechazadas.")


def main():
    print("=" * 78)
    print("AUDITORÍA INDEPENDIENTE DEL TEOREMA Q (5 CÚBICOS IT) — R5")
    print("=" * 78)

    y_graphs = make_Y_multigraphs()
    targets = [
        ("P3",   "data/cert_Y_P3.json",  "6. P3"),
        ("K3,3", "data/cert_Y_K33.json", "7. K3,3 (M6)"),
        ("M8",   "data/cert_Y_M8.json",  "9. M8"),
        ("P5",   "data/cert_Y_P5.json",  "11. P5"),
        ("M10",  "data/cert_Y_M10.json", "12. M10"),
    ]

    first_cert = None
    for idx, (label, path, y_key) in enumerate(targets):
        t0 = time.time()
        with open(path, "r", encoding="utf-8") as fh:
            cert = json.load(fh)
        if first_cert is None:
            first_cert = cert

        n_exp, edges_exp, _ = y_graphs[y_key]
        G_exp = to_nx_multigraph(n_exp, edges_exp)

        print(f"\n[{label}] {path}")
        hom_info = audit_certificate(cert, expected_graph_nx=G_exp, inspect_len32=(label == "K3,3"))
        t1 = time.time()
        c = hom_info["counts"]
        print(f"  Isomorfismo con {y_key} (|V|={n_exp}, |E|={len(edges_exp)}, bipartito={nx.is_bipartite(G_exp)}): OK")
        print(f"  Base unimodular H_1(Y;Z)->Z^{cert['graph']['beta']} (|det|=1) y F_simple: OK")
        print(f"  Auditoría SymPy DAG: OK ({t1 - t0:.2f}s) | nodos visitados={c['visited_nodes']} "
              f"(branch={c['branch']}, word_leaf={c['word_leaf']}, full_rank={c['full_rank']})")
        print(f"  Cobertura hijos: igualdad_exacta={c['exact_child_eq']}, subsunción_propia={c['strict_subsumptions']} | "
              f"largos palabras={dict(sorted(c['word_lengths'].items()))}")

        hist = stress_test_unnormalized(cert, hom_info, n_trials=2000, seed=5000 + idx)
        t2 = time.time()
        print(f"  Monte Carlo sin normalizar (2000 cubrimientos aleatorios): OK ({t2 - t1:.2f}s) | largos={hist}")

    print("\n[Pruebas de mutación sobre el auditor]:")
    run_mutation_tests(first_cert)

    # También comprobar los certificados extra (K4 sin rango completo, P4/Q3)
    extras = [
        ("M4/K4_v1", "data/cert_Y_M4.json", "2. K4"),
        ("P4/Q3_v1", "data/cert_Y_P4.json", "10. Q3 (P4)"),
    ]
    print("\n[Chequeo adicional de certificados extra]:")
    for label, path, y_key in extras:
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as fh:
                cert = json.load(fh)
            n_exp, edges_exp, _ = y_graphs[y_key]
            hom_info = audit_certificate(cert, expected_graph_nx=to_nx_multigraph(n_exp, edges_exp))
            c = hom_info["counts"]
            print(f"  [{label}] OK | nodos={c['visited_nodes']} (branch={c['branch']}, leaf={c['word_leaf']}, full_rank={c['full_rank']})")

    print("\n=== AUDITORÍA INDEPENDIENTE DE Q COMPLETADA CON 0 FALLOS ===")


if __name__ == "__main__":
    main()
