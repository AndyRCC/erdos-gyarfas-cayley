"""
lattices_y.py — Exact lattice algebra with SymPy for the multigraphs of the list Y, used by the second verifier.
"""

from __future__ import annotations
import math
import time
import random
from collections import defaultdict, deque
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

Vec = Tuple[int, ...]
HNF = Tuple[Vec, ...]  # tupla de r filas (0 <= r <= beta) en Forma Normal de Hermite por filas


# ==============================================================================
# 1. Álgebra exacta de subretículos en Z^beta (Forma Normal de Hermite por filas)
# ==============================================================================

def canon_vec(v: Vec) -> Vec:
    """Representante canónico salvo signo (primera coordenada no nula > 0)."""
    for c in v:
        if c < 0:
            return tuple(-x for x in v)
        if c > 0:
            return v
    return v


def _egcd(a: int, b: int) -> Tuple[int, int, int]:
    """Devuelve (g, s, t) con g = gcd(a, b) >= 0 y s*a + t*b = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def hnf_rows(rows: Sequence[Sequence[int]], beta: int) -> HNF:
    """
    Calcula la Forma Normal de Hermite (por filas) canónica y única del subretículo de Z^beta
    generado por `rows`:
    - Devuelve r filas no nulas (0 <= r <= beta) con pivotes en columnas estrictamente crecientes
      p_0 < p_1 < ... < p_{r-1}.
    - Cada pivote A[i][p_i] > 0.
    - Para todo k < i, 0 <= A[k][p_i] < A[i][p_i].
    Esta forma es ÚNICA para cada subretículo M ⊆ Z^beta (de cualquier rango r <= beta).
    """
    mat = [list(r) for r in rows if any(x != 0 for x in r)]
    if not mat:
        return ()
    m = len(mat)
    piv_row = 0
    piv_cols: List[int] = []

    for col in range(beta):
        # Buscar si hay alguna fila >= piv_row con entrada no nula en col
        nz = [i for i in range(piv_row, m) if mat[i][col] != 0]
        if not nz:
            continue
        # Usar algoritmo de Euclides extendido para reducir todas las filas >= piv_row en `col`
        # Primero mover la de menor |valor| a piv_row
        best = min(nz, key=lambda i: abs(mat[i][col]))
        mat[piv_row], mat[best] = mat[best], mat[piv_row]
        if mat[piv_row][col] < 0:
            mat[piv_row] = [-x for x in mat[piv_row]]
        for i in range(piv_row + 1, m):
            if mat[i][col] == 0:
                continue
            a = mat[piv_row][col]
            b = mat[i][col]
            g, s, t = _egcd(a, b)
            u = b // g
            v = a // g
            row_p = mat[piv_row]
            row_i = mat[i]
            # Nueva fila pivote = s*row_p + t*row_i  (col = g > 0)
            # Nueva fila i      = -u*row_p + v*row_i (col = 0)
            mat[piv_row] = [s * row_p[c] + t * row_i[c] for c in range(beta)]
            mat[i] = [-u * row_p[c] + v * row_i[c] for c in range(beta)]
        # Reducir las filas anteriores k < piv_row módulo mat[piv_row][col]
        piv_val = mat[piv_row][col]
        assert piv_val > 0
        for k in range(piv_row):
            q = mat[k][col] // piv_val  # división entera (piso) en Python -> resto en [0, piv_val)
            if q != 0:
                mat[k] = [mat[k][c] - q * mat[piv_row][c] for c in range(beta)]
        piv_cols.append(col)
        piv_row += 1
        if piv_row == m:
            break

    return tuple(tuple(mat[i]) for i in range(piv_row))


def hnf_pivots(M: HNF) -> List[int]:
    pivs = []
    for row in M:
        for c, val in enumerate(row):
            if val != 0:
                pivs.append(c)
                break
    return pivs


def vec_in_hnf(v: Vec, M: HNF) -> bool:
    """Comprueba exactamente si v ∈ M (funciona para cualquier rango r <= beta)."""
    rem = list(v)
    for row in M:
        # encontrar pivote de row
        p = 0
        while row[p] == 0:
            p += 1
        # Si hay algo no nulo antes de p que no se eliminó, esperar: las filas están ordenadas por p creciente
        if rem[p] % row[p] != 0:
            return False
        q = rem[p] // row[p]
        if q != 0:
            for c in range(p, len(rem)):
                rem[c] -= q * row[c]
    return all(x == 0 for x in rem)


def hnf_add_vec(M: HNF, v: Vec, beta: int) -> HNF:
    """Devuelve la HNF canónica de M + Z·v."""
    return hnf_rows(list(M) + [v], beta)


def hnf_det(M: HNF, beta: int) -> int:
    """Determinante (= índice [Z^beta : M]) para M de rango completo beta."""
    assert len(M) == beta
    det = 1
    for i in range(beta):
        det *= M[i][i]
    return det


def enumerate_superlattices(M: HNF, beta: int) -> List[HNF]:
    """
    Dado M de rango completo beta (HNF triangular superior de tamaño beta x beta),
    enumera EXACTAMENTE TODOS los superretículos L con M ⊆ L ⊆ Z^beta (en su HNF única).
    Algoritmo recursivo de abajo hacia arriba (fila i = beta-1 .. 0) por congruencias exactas.
    """
    assert len(M) == beta
    results: List[HNF] = []
    L_rows: List[Optional[List[int]]] = [None] * beta

    def divs(n: int) -> List[int]:
        out = []
        for k in range(1, int(math.isqrt(n)) + 1):
            if n % k == 0:
                out.append(k)
                if k * k != n:
                    out.append(n // k)
        out.sort()
        return out

    def build_row(i: int):
        if i < 0:
            results.append(tuple(tuple(r) for r in L_rows))
            return
        m_ii = M[i][i]
        for a_ii in divs(m_ii):
            q_i = m_ii // a_ii
            # Construir a_{i, j} para j = i+1 .. beta-1 satisfaciendo:
            # r_i(M) - q_i * r_i(L) ∈ span(r_{i+1}(L), ..., r_{beta-1}(L))
            cur_row = [0] * beta
            cur_row[i] = a_ii
            # residuo = r_i(M) - q_i * r_i(L) ya reducido en cols <= i (donde vale 0)
            rem = list(M[i])
            rem[i] = 0  # m_ii - q_i * a_ii == 0

            def fill_col(j: int, rem_j: List[int]):
                if j == beta:
                    L_rows[i] = list(cur_row)
                    build_row(i - 1)
                    return
                a_jj = L_rows[j][j]
                # Necesitamos rem_j[j] - q_i * a_{ij} ≡ 0 (mod a_jj), con 0 <= a_{ij} < a_jj.
                # Es decir: q_i * x ≡ rem_j[j] (mod a_jj).
                rhs = rem_j[j] % a_jj
                g = math.gcd(q_i, a_jj)
                if rhs % g != 0:
                    return
                step = a_jj // g
                # Resolver (q_i/g) * x ≡ (rhs/g) (mod step)
                x0 = ((rhs // g) * pow(q_i // g, -1, step)) % step
                for t in range(g):
                    x = x0 + t * step
                    cur_row[j] = x
                    # Actualizar residuo tras sustraer q_i * x en col j y luego reducir col j con L_rows[j]
                    val_j = rem_j[j] - q_i * x
                    assert val_j % a_jj == 0
                    q_j = val_j // a_jj
                    new_rem = list(rem_j)
                    new_rem[j] = 0
                    for c in range(j + 1, beta):
                        new_rem[c] -= q_j * L_rows[j][c]
                    fill_col(j + 1, new_rem)

            fill_col(i + 1, rem)

    build_row(beta - 1)
    return results


def reduce_mod_hnf(v: Sequence[int], L: HNF) -> Vec:
    """Representante canónico de v + L en Z^beta / L (para L de rango completo beta)."""
    rem = list(v)
    beta = len(L)
    for i in range(beta):
        piv = L[i][i]
        q = rem[i] // piv
        if q != 0:
            row = L[i]
            for c in range(i, beta):
                rem[c] -= q * row[c]
    return tuple(rem)


# ==============================================================================
# 2. Modelo de multigrafo Y, árbol generador, palabras y verificación directa
# ==============================================================================

class MultigraphModel:
    def __init__(self, name: str, n: int, edges: List[Tuple[int, int]]):
        """
        n: número de vértices (0..n-1)
        edges: lista de aristas no dirigidas (u, v) con u != v (sin lazos).
        Calcula árbol generador BFS, vectores de voltaje en Z^beta, conjunto prohibido F_simple.
        """
        self.name = name
        self.n = n
        self.edges = list(edges)
        self.m = len(edges)
        self.beta = self.m - self.n + 1

        # Adyacencia: adj[u] = lista de (v, eid, dir in {+1, -1})
        self.adj: List[List[Tuple[int, int, int]]] = [[] for _ in range(n)]
        for eid, (u, v) in enumerate(edges):
            assert u != v, "El multigrafo no debe tener lazos"
            self.adj[u].append((v, eid, 1))
            self.adj[v].append((u, eid, -1))

        # Árbol generador por BFS desde 0
        vis = {0}
        q = deque([0])
        tree_eids: Set[int] = set()
        while q:
            u = q.popleft()
            for v, eid, _ in self.adj[u]:
                if v not in vis:
                    vis.add(v)
                    tree_eids.add(eid)
                    q.append(v)
        assert len(vis) == n, "El multigrafo debe ser conexo"
        assert len(tree_eids) == n - 1

        # Asignar vectores de voltaje en Z^beta: 0 en el árbol, e_k en las co-aristas
        self.edge_vec: List[Vec] = [(0,) * self.beta for _ in range(self.m)]
        k = 0
        for eid in range(self.m):
            if eid not in tree_eids:
                v = [0] * self.beta
                v[k] = 1
                self.edge_vec[eid] = tuple(v)
                k += 1
        assert k == self.beta

        # Conjunto prohibido de simplicidad F_simple: diferencias de aristas paralelas
        by_pair: Dict[Tuple[int, int], List[Tuple[int, int]]] = defaultdict(list)
        for eid, (u, v) in enumerate(edges):
            if u < v:
                by_pair[(u, v)].append((eid, 1))
            else:
                by_pair[(v, u)].append((eid, -1))
        F: Set[Vec] = set()
        for pair, lst in by_pair.items():
            for i in range(len(lst)):
                e1, s1 = lst[i]
                v1 = tuple(s1 * c for c in self.edge_vec[e1])
                for j in range(i + 1, len(lst)):
                    e2, s2 = lst[j]
                    v2 = tuple(s2 * c for c in self.edge_vec[e2])
                    diff = tuple(v1[c] - v2[c] for c in range(self.beta))
                    assert any(x != 0 for x in diff)
                    F.add(canon_vec(diff))
        self.F_simple: FrozenSet[Vec] = frozenset(F)

    def analyze_walk(self, start_v: int, steps: Sequence[Tuple[int, int]]) -> Optional[Tuple[Vec, FrozenSet[Vec]]]:
        """
        Analiza una caminata cerrada sin backtracking cíclico desde start_v.
        steps = lista de (eid, dir) donde dir ∈ {+1, -1}.
        Devuelve (f(w), D(w)) donde D(w) son las diferencias canónicas de voltajes entre
        visitas distintas al mismo vértice de Y. Devuelve None si 0 ∈ D(w).
        """
        L_len = len(steps)
        assert L_len >= 4
        # Verificar sin backtracking cíclico
        for i in range(L_len):
            e1, d1 = steps[i]
            e2, d2 = steps[(i + 1) % L_len]
            if e1 == e2 and d1 == -d2:
                return None

        cur_v = start_v
        cur_x = (0,) * self.beta
        visits: Dict[int, List[Vec]] = defaultdict(list)
        for i, (eid, d) in enumerate(steps):
            visits[cur_v].append(cur_x)
            u, w = self.edges[eid]
            if d == 1:
                assert cur_v == u
                nxt_v = w
                ev = self.edge_vec[eid]
                cur_x = tuple(cur_x[c] + ev[c] for c in range(self.beta))
            else:
                assert cur_v == w
                nxt_v = u
                ev = self.edge_vec[eid]
                cur_x = tuple(cur_x[c] - ev[c] for c in range(self.beta))
            cur_v = nxt_v
        assert cur_v == start_v, "La caminata no cierra en el vértice base"
        fw = cur_x

        D: Set[Vec] = set()
        for v, xs in visits.items():
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    diff = tuple(xs[i][c] - xs[j][c] for c in range(self.beta))
                    if all(x == 0 for x in diff):
                        return None
                    D.add(canon_vec(diff))
        return fw, frozenset(D)

    def verify_walk_in_cover(self, start_v: int, steps: Sequence[Tuple[int, int]], L: HNF) -> bool:
        """Verifica directamente en el grafo derivado Gamma_L (sin usar D(w)) que es un ciclo simple."""
        cur_v = start_v
        cur_x = (0,) * self.beta
        seen = set()
        for eid, d in steps:
            st = (cur_v, cur_x)
            if st in seen:
                return False
            seen.add(st)
            u, w = self.edges[eid]
            ev = self.edge_vec[eid]
            if d == 1:
                assert cur_v == u
                cur_v = w
                cur_x = reduce_mod_hnf([cur_x[c] + ev[c] for c in range(self.beta)], L)
            else:
                assert cur_v == w
                cur_v = u
                cur_x = reduce_mod_hnf([cur_x[c] - ev[c] for c in range(self.beta)], L)
        return cur_v == start_v and cur_x == (0,) * self.beta and len(seen) == len(steps)

    def build_derived_graph(self, L: HNF) -> Dict[Tuple[int, Vec], List[Tuple[int, Vec]]]:
        """Construye la lista de adyacencia del grafo derivado Gamma_L y verifica simplicidad."""
        # Generar todos los representantes de Z^beta / L: 0 <= x_i < L[i][i]
        import itertools
        ranges = [range(L[i][i]) for i in range(self.beta)]
        elems = list(itertools.product(*ranges))
        adj: Dict[Tuple[int, Vec], List[Tuple[int, Vec]]] = {}
        for v in range(self.n):
            for x in elems:
                nbs = []
                for w, eid, d in self.adj[v]:
                    ev = self.edge_vec[eid]
                    if d == 1:
                        nx = reduce_mod_hnf([x[c] + ev[c] for c in range(self.beta)], L)
                    else:
                        nx = reduce_mod_hnf([x[c] - ev[c] for c in range(self.beta)], L)
                    nbs.append((w, nx))
                assert len(set(nbs)) == len(nbs), f"Grafo derivado NO simple en L={L}!"
                adj[(v, x)] = nbs
        return adj

    def find_pow2_cycle_cover(self, L: HNF, lengths=(4, 8, 16, 32)) -> Optional[Tuple[int, List[Tuple[int, Vec]]]]:
        """
        Busca por DFS exacto un ciclo simple de largo en `lengths` en el grafo derivado real Gamma_L.
        Prueba desde TODOS los vértices base (v, 0) (por simetría de traslación en la fibra Z^beta/L,
        todo ciclo se traslada a uno que pasa por algún (v, 0)).
        """
        adj = self.build_derived_graph(L)
        total_v = len(adj)
        zero = (0,) * self.beta
        for target_L in lengths:
            if target_L > total_v:
                continue
            for v0 in range(self.n):
                start = (v0, zero)
                # Poda BFS de distancias exactas desde start hasta radio target_L // 2
                dist = {start: 0}
                q = deque([start])
                max_d = target_L // 2
                while q:
                    u = q.popleft()
                    du = dist[u]
                    if du >= max_d:
                        continue
                    for nb in adj[u]:
                        if nb not in dist:
                            dist[nb] = du + 1
                            q.append(nb)

                vis = {start}
                path = [start]
                found: Optional[List[Tuple[int, Vec]]] = None

                def dfs(u, depth):
                    nonlocal found
                    if found is not None:
                        return
                    rem = target_L - depth
                    if rem == 1:
                        if start in adj[u]:
                            found = list(path)
                        return
                    for nb in adj[u]:
                        if nb in vis:
                            continue
                        # Poda por distancia a start cuando rem - 1 <= max_d
                        if rem - 1 <= max_d:
                            dnb = dist.get(nb)
                            if dnb is None or dnb > rem - 1:
                                continue
                        vis.add(nb)
                        path.append(nb)
                        dfs(nb, depth + 1)
                        path.pop()
                        vis.remove(nb)
                        if found is not None:
                            return

                for nb in adj[start]:
                    vis.add(nb)
                    path.append(nb)
                    dfs(nb, 1)
                    path.pop()
                    vis.remove(nb)
                    if found is not None:
                        # Verificación independiente del ciclo
                        assert len(found) == target_L and len(set(found)) == target_L
                        for idx in range(target_L):
                            assert found[(idx + 1) % target_L] in adj[found[idx]]
                        return target_L, found
        return None


# ==============================================================================
# 3. Generador de palabras candidatas (C4, C8, C16) con soporte dirigido a subretículos M
# ==============================================================================

def enumerate_closed_walks(model: MultigraphModel, length: int, start_v: int = 0,
                           limit: int = 200_000, only_homological: bool = False) -> List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]]:
    """
    Enumera caminatas cerradas sin backtracking cíclico de largo `length` desde `start_v`
    que son simples en el cubrimiento universal (0 ∉ D(w)).
    Si only_homological=True, exige f(w) = 0 (poda exacta L1 en Z^beta).
    """
    out = []
    # Distancias mínimas en Y hacia start_v
    dist_y = {start_v: 0}
    q = deque([start_v])
    while q:
        u = q.popleft()
        for w, _, _ in model.adj[u]:
            if w not in dist_y:
                dist_y[w] = dist_y[u] + 1
                q.append(w)

    zero = (0,) * model.beta
    vis_univ = {(start_v, zero)}
    path: List[Tuple[int, int]] = []
    seen_sig: Set[Tuple[Vec, FrozenSet[Vec]]] = set()

    def dfs(u: int, x: Vec, step: int, last_e: int, last_d: int):
        if len(out) >= limit:
            return
        rem = length - step
        if dist_y[u] > rem:
            return
        if only_homological:
            # Cota L1: cada paso cambia a lo sumo 1 coordenada en ±1 (porque cada arista tiene peso L1 <= 1!)
            if sum(abs(c) for c in x) > rem:
                return
        if rem == 1:
            for w, eid, d in model.adj[u]:
                if w != start_v:
                    continue
                if eid == last_e and d == -last_d:
                    continue
                # Sin backtracking cíclico con el primer paso
                if eid == path[0][0] and d == -path[0][1]:
                    continue
                ev = model.edge_vec[eid]
                nx = tuple(x[c] + d * ev[c] for c in range(model.beta))
                if only_homological and nx != zero:
                    continue
                path.append((eid, d))
                res = model.analyze_walk(start_v, path)
                if res is not None:
                    fw, D = res
                    sig = (canon_vec(fw), D)
                    if sig not in seen_sig:
                        seen_sig.add(sig)
                        out.append((start_v, tuple(path), fw, D))
                path.pop()
            return

        for w, eid, d in model.adj[u]:
            if eid == last_e and d == -last_d:
                continue
            ev = model.edge_vec[eid]
            nx = tuple(x[c] + d * ev[c] for c in range(model.beta))
            st = (w, nx)
            if st in vis_univ:
                continue
            vis_univ.add(st)
            path.append((eid, d))
            dfs(w, nx, step + 1, eid, d)
            path.pop()
            vis_univ.remove(st)
            if len(out) >= limit:
                return

    for w, eid, d in model.adj[start_v]:
        ev = model.edge_vec[eid]
        nx = tuple(d * ev[c] for c in range(model.beta))
        st = (w, nx)
        vis_univ.add(st)
        path.append((eid, d))
        dfs(w, nx, 1, eid, d)
        path.pop()
        vis_univ.remove(st)
        if len(out) >= limit:
            break
    return out


def find_best_word_for_M(
    model: MultigraphModel,
    M: HNF,
    word_pool: List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]],
    on_the_fly_lengths: Tuple[int, ...] = (4, 8),
) -> Optional[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec], List[HNF]]]:
    """
    Busca una palabra w con f(w) ∈ M y D(w) ∩ M = ∅ que MINIMICE el número de hijos
    supervivientes (distintos y compatibles con F_simple) M + Z·d.
    Si un C4/C8 da 0 hijos supervivientes, regresa INMEDIATAMENTE!
    """
    beta = model.beta
    F = model.F_simple
    best = None
    best_score = (10**9, 10**9)

    for w in word_pool:
        sv, steps, fw, D = w
        if not vec_in_hnf(fw, M):
            continue
        if any(vec_in_hnf(d, M) for d in D):
            continue
        # Calcular hijos supervivientes únicos
        children: Set[HNF] = set()
        for d in D:
            M2 = hnf_add_vec(M, d, beta)
            if any(vec_in_hnf(f_vec, M2) for f_vec in F):
                continue
            children.add(M2)
        # Preferir menos hijos; a igualdad, preferir hijos que aumentan rango o tienen menor det!
        score = (len(children), len(steps))
        if score < best_score:
            best_score = score
            best = (sv, steps, fw, D, sorted(children))
            if len(children) == 0:
                return best  # ¡Poda instantánea!
    return best


def find_valid_walk_for_M_dfs(
    model: MultigraphModel,
    M: HNF,
    length: int,
    max_nodes: int = 200_000,
    max_found: int = 10,
) -> List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]]:
    """
    Búsqueda dirigida "al vuelo" de una caminata cerrada de largo `length` válida en el retículo
    virtual M (f(w) ∈ M y D(w) ∩ M = ∅). Útil cuando el pool precalculado no cubre algún nodo M!
    """
    beta = model.beta
    results = []
    seen_sig = set()
    nodes = 0

    for start_v in range(model.n):
        dist_y = {start_v: 0}
        q = deque([start_v])
        while q:
            u = q.popleft()
            for w, _, _ in model.adj[u]:
                if w not in dist_y:
                    dist_y[w] = dist_y[u] + 1
                    q.append(w)

        path: List[Tuple[int, int]] = []
        visits: Dict[int, List[Vec]] = defaultdict(list)
        zero = (0,) * beta
        visits[start_v].append(zero)

        def dfs(u: int, x: Vec, step: int, last_e: int, last_d: int):
            nonlocal nodes
            if len(results) >= max_found or nodes >= max_nodes:
                return
            nodes += 1
            rem = length - step
            if dist_y[u] > rem:
                return
            if rem == 1:
                for w, eid, d in model.adj[u]:
                    if w != start_v:
                        continue
                    if eid == last_e and d == -last_d:
                        continue
                    if eid == path[0][0] and d == -path[0][1]:
                        continue
                    ev = model.edge_vec[eid]
                    nx = tuple(x[c] + d * ev[c] for c in range(beta))
                    if not vec_in_hnf(nx, M):
                        continue
                    path.append((eid, d))
                    res = model.analyze_walk(start_v, path)
                    if res is not None:
                        fw, D = res
                        if vec_in_hnf(fw, M) and not any(vec_in_hnf(dv, M) for dv in D):
                            sig = (canon_vec(fw), D)
                            if sig not in seen_sig:
                                seen_sig.add(sig)
                                results.append((start_v, tuple(path), fw, D))
                    path.pop()
                    if len(results) >= max_found:
                        return
                return

            for w, eid, d in model.adj[u]:
                if eid == last_e and d == -last_d:
                    continue
                ev = model.edge_vec[eid]
                nx = tuple(x[c] + d * ev[c] for c in range(beta))
                # Comprobar que nx - old_x ∉ M para toda visita previa a w
                conflict = False
                for ox in visits[w]:
                    diff = tuple(nx[c] - ox[c] for c in range(beta))
                    if vec_in_hnf(diff, M):
                        conflict = True
                        break
                if conflict:
                    continue
                visits[w].append(nx)
                path.append((eid, d))
                dfs(w, nx, step + 1, eid, d)
                path.pop()
                visits[w].pop()
                if len(results) >= max_found or nodes >= max_nodes:
                    return

        for w, eid, d in model.adj[start_v]:
            ev = model.edge_vec[eid]
            nx = tuple(d * ev[c] for c in range(beta))
            visits[w].append(nx)
            path.append((eid, d))
            dfs(w, nx, 1, eid, d)
            path.pop()
            visits[w].pop()
            if len(results) >= max_found or nodes >= max_nodes:
                break
        if len(results) >= max_found:
            break
    return results


# ==============================================================================
# 4. Probador de ramificación y poda con certificado completo
# ==============================================================================

def prove_multigraph(
    model: MultigraphModel,
    word_pool: List[Tuple[int, Tuple[Tuple[int, int], ...], Vec, FrozenSet[Vec]]],
    max_leaf_det: int = 200,
    max_nodes: int = 5000,
    verbose: bool = True,
) -> Dict:
    """
    Intenta construir un árbol de prueba exacto desde M = {0} probando que TODO cubrimiento
    abeliano simple de `model` tiene un ciclo simple de largo potencia de 2.
    """
    t0 = time.time()
    beta = model.beta
    F = model.F_simple

    proved_sublattices: Set[HNF] = set()
    proved_full_L: Dict[HNF, Tuple[str, int]] = {}  # L -> (metodo, largo)
    stats = {
        "internal_nodes": 0,
        "simplicity_pruned": 0,
        "cache_hits": 0,
        "zero_child_prunes": 0,
        "full_rank_leaves": 0,
        "max_full_rank_det": 0,
        "superlattices_checked": 0,
        "superlattices_by_word": 0,
        "superlattices_by_dfs": 0,
        "max_cycle_len": 0,
        "on_the_fly_added": 0,
        "used_words": set(),
    }

    def solve_full_rank(M: HNF) -> bool:
        det = hnf_det(M, beta)
        stats["full_rank_leaves"] += 1
        if det > stats["max_full_rank_det"]:
            stats["max_full_rank_det"] = det
        if det > max_leaf_det:
            raise RuntimeError(f"Hoja de rango completo con det={det} > max_leaf_det={max_leaf_det}: M={M}")
        supers = enumerate_superlattices(M, beta)
        for L in supers:
            if any(vec_in_hnf(f_vec, L) for f_vec in F):
                continue
            if L in proved_full_L:
                continue
            stats["superlattices_checked"] += 1
            # 1. Probar pool de palabras (y verificar en grafo real!)
            hit = None
            for w in word_pool:
                sv, steps, fw, D = w
                if vec_in_hnf(fw, L) and not any(vec_in_hnf(dv, L) for dv in D):
                    assert model.verify_walk_in_cover(sv, steps, L), "Error modelo vs grafo!"
                    hit = ("word", len(steps))
                    stats["superlattices_by_word"] += 1
                    break
            if hit is None:
                # 2. Búsqueda DFS exacta en el grafo derivado real Gamma_L
                res = model.find_pow2_cycle_cover(L, (4, 8, 16, 32))
                if res is None:
                    raise RuntimeError(f"¡POSIBLE CONTRAEJEMPLO! Sin ciclo <= 32 en {model.name} para L={L} (det={hnf_det(L, beta)})")
                clen, _ = res
                hit = ("dfs", clen)
                stats["superlattices_by_dfs"] += 1
            proved_full_L[L] = hit
            if hit[1] > stats["max_cycle_len"]:
                stats["max_cycle_len"] = hit[1]
        proved_sublattices.add(M)
        return True

    def solve(M: HNF, depth: int = 0) -> bool:
        if M in proved_sublattices:
            stats["cache_hits"] += 1
            return True
        if any(vec_in_hnf(f_vec, M) for f_vec in F):
            stats["simplicity_pruned"] += 1
            proved_sublattices.add(M)
            return True
        if len(M) == beta:
            return solve_full_rank(M)

        if stats["internal_nodes"] >= max_nodes:
            raise RuntimeError(f"Superado max_nodes={max_nodes} en {model.name} (depth={depth}, rank={len(M)})")

        best = find_best_word_for_M(model, M, word_pool)
        if best is None:
            # Buscar palabra al vuelo para este subretículo M (largos 4, 8, 16)
            for l_try in (4, 8, 16):
                extra = find_valid_walk_for_M_dfs(model, M, l_try, max_nodes=150_000, max_found=5)
                if extra:
                    word_pool.extend(extra)
                    stats["on_the_fly_added"] += len(extra)
                    best = find_best_word_for_M(model, M, word_pool)
                    if best is not None:
                        break
        if best is None:
            raise RuntimeError(f"Sin palabra válida para M={M} (rank={len(M)}) en {model.name}!")

        sv, steps, fw, D, children = best
        stats["internal_nodes"] += 1
        stats["used_words"].add((sv, steps, len(steps)))
        if len(steps) > stats["max_cycle_len"]:
            stats["max_cycle_len"] = len(steps)
        if len(children) == 0:
            stats["zero_child_prunes"] += 1
            proved_sublattices.add(M)
            return True

        # Ordenar hijos: primero los de mayor rango (o menor det si full rank) para poblar caché
        children.sort(key=lambda c: (-len(c), sum(abs(x) for r in c for x in r)))
        for child in children:
            solve(child, depth + 1)

        proved_sublattices.add(M)
        return True

    solve(())
    stats["elapsed_s"] = round(time.time() - t0, 2)
    stats["num_used_words"] = len(stats["used_words"])
    stats["proved_full_L_count"] = len(proved_full_L)
    if verbose:
        print(f"  [PROVED] {model.name} (beta={beta}) en {stats['elapsed_s']}s:")
        print(f"    nodos internos={stats['internal_nodes']}, podas 0-hijos={stats['zero_child_prunes']}, "
              f"cache_hits={stats['cache_hits']}, on_the_fly={stats['on_the_fly_added']}")
        print(f"    hojas rango completo={stats['full_rank_leaves']} (max det={stats['max_full_rank_det']}), "
              f"superretículos únicos={stats['proved_full_L_count']} "
              f"(palabra={stats['superlattices_by_word']}, dfs={stats['superlattices_by_dfs']})")
        print(f"    palabras distintas usadas={stats['num_used_words']}, largo máximo ciclo={stats['max_cycle_len']}")
    return stats


# ==============================================================================
# 5. Pruebas de sanidad del álgebra de retículos + prueba de theta_3, C4^(2,1), K4
# ==============================================================================

def sanity_test_hnf():
    """Verifica HNF y enumeración de superretículos contra fuerza bruta en Z^2 y Z^3."""
    # Test 1: Z^2 — todos los retículos de índice <= 12
    all_z2 = []
    for idx in range(1, 13):
        for a in range(1, idx + 1):
            if idx % a == 0:
                d = idx // a
                for b in range(a):
                    # HNF superior: filas (a, b) y (0, d) con 0 <= b < d!
                    pass
    # Generar todas las HNF superiores de Z^2 de índice <= 12: filas (a, b) y (0, d), 0 <= b < d
    all_upper_z2 = set()
    for idx in range(1, 13):
        for a in range(1, idx + 1):
            if idx % a == 0:
                d = idx // a
                for b in range(d):
                    all_upper_z2.add(((a, b), (0, d)))
    for M in all_upper_z2:
        supers = set(enumerate_superlattices(M, 2))
        brute = {L for L in all_upper_z2 if all(vec_in_hnf(r, L) for r in M)}
        assert supers == brute, f"Discrepancia Z^2 en {M}: {supers ^ brute}"

    # Test 2: Z^3 — fuerza bruta en 30 retículos aleatorios de índice <= 12
    all_upper_z3 = set()
    for idx in range(1, 13):
        for a in range(1, idx + 1):
            if idx % a != 0:
                continue
            rem = idx // a
            for b in range(1, rem + 1):
                if rem % b != 0:
                    continue
                c = rem // b
                for x12 in range(b):
                    for x13 in range(c):
                        for x23 in range(c):
                            all_upper_z3.add(((a, x12, x13), (0, b, x23), (0, 0, c)))
    rng = random.Random(123)
    sample_z3 = rng.sample(sorted(all_upper_z3), 40)
    for M in sample_z3:
        supers = set(enumerate_superlattices(M, 3))
        brute = {L for L in all_upper_z3 if all(vec_in_hnf(r, L) for r in M)}
        assert supers == brute, f"Discrepancia Z^3 en {M}: {supers ^ brute}"
        # También comprobar que hnf_rows es idempotente y permutación-invariante
        rows_shuf = list(M)
        rng.shuffle(rows_shuf)
        assert hnf_rows(rows_shuf, 3) == M
    print("[Sanity OK] HNF y enumeración exacta de superretículos verificadas contra fuerza bruta en Z^2 (todos det<=12) y Z^3 (40 muestras det<=12).")


def build_models() -> Dict[str, MultigraphModel]:
    models = {}
    # 1. theta_3: 2 vértices, 3 aristas paralelas
    models["theta_3"] = MultigraphModel("theta_3", 2, [(0, 1), (0, 1), (0, 1)])
    # 2. C4^{(2,1)}: 4-ciclo 0-1-2-3-0 con aristas dobles en 0-1 y 2-3
    models["C4_(2,1)"] = MultigraphModel("C4_(2,1)", 4, [(0, 1), (0, 1), (1, 2), (2, 3), (2, 3), (3, 0)])
    # 3. K4: grafo completo en 4 vértices
    models["K4"] = MultigraphModel("K4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    # 4. Q3: 3-cubo (vértices 0..7 en binario)
    q3_edges = []
    for u in range(8):
        for bit in (1, 2, 4):
            v = u ^ bit
            if u < v:
                q3_edges.append((u, v))
    models["Q3"] = MultigraphModel("Q3", 8, q3_edges)
    return models


def run_target(model: MultigraphModel, include_4=True, include_8=True, include_16_hom=True,
               max_16_hom=400, max_leaf_det=200, max_nodes=3000):
    print(f"\n--- Preparando pool de palabras para {model.name} (|V|={model.n}, |E|={model.m}, beta={model.beta}, |F|={len(model.F_simple)}) ---")
    pool = []
    seen = set()

    def add_walks(ws):
        for w in ws:
            sig = (canon_vec(w[2]), w[3])
            if sig not in seen:
                seen.add(sig)
                pool.append(w)

    if include_4:
        for v in range(model.n):
            add_walks(enumerate_closed_walks(model, 4, start_v=v, limit=5000))
    n4 = len(pool)
    if include_8:
        for v in range(model.n):
            add_walks(enumerate_closed_walks(model, 8, start_v=v, limit=20000))
    n8 = len(pool) - n4
    if include_16_hom:
        # Buscar palabras homológicamente triviales (f=0) de largo 16 desde vértice 0
        add_walks(enumerate_closed_walks(model, 16, start_v=0, limit=max_16_hom, only_homological=True))
    n16 = len(pool) - n4 - n8
    print(f"  Pool inicial: {n4} palabras C4, {n8} palabras C8, {n16} palabras C16 homológicas (total {len(pool)})")
    # Ordenar pool: primero C4, luego C8, luego C16 ordenados por |D(w)|
    pool.sort(key=lambda w: (len(w[1]), len(w[3])))
    return prove_multigraph(model, pool, max_leaf_det=max_leaf_det, max_nodes=max_nodes)


if __name__ == "__main__":
    sanity_test_hnf()
    models = build_models()
    run_target(models["theta_3"], include_4=True, include_8=False, include_16_hom=True, max_16_hom=100)
    run_target(models["C4_(2,1)"], include_4=True, include_8=True, include_16_hom=True, max_16_hom=300)
    run_target(models["K4"], include_4=True, include_8=True, include_16_hom=True, max_16_hom=300)
