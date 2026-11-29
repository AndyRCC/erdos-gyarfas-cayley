"""
sharpness_3750.py — Sharpness of the bound 32 (result R5): builds explicitly the metabelian group of order 3750,
G = F_5^4 x| C_6, checks that its cubic Cayley graph is the covering Gamma_5 of K_{3,3} and that it has no
C4, C8 or C16.
"""

from __future__ import annotations
import itertools
import time
from collections import deque
from typing import Dict, List, Optional, Tuple


# ==============================================================================
# 1. Construcción explícita de K_{3,3} = Cay(C_6, {±1, 3}) y del cubrimiento Γ_N
# ==============================================================================

def build_K33():
    """
    Vértices 0..5 = Z_6.
    Aristas dirigidas de referencia:
      e_0..e_5: ciclo (i -> (i+1)%6)   [generador +1]
      e_6..e_8: cuerdas (i -> i+3) para i=0,1,2  [generador +3]
    Árbol generador T: e_0=(0,1), e_1=(1,2), e_2=(2,3), e_3=(3,4), e_4=(4,5). (5 aristas)
    Co-aristas (base de H_1(K_{3,3}; Z) ≅ Z^4):
      c_0 = e_5 = (5 -> 0)   [ciclo fund.: 0-1-2-3-4-5-0]
      c_1 = e_6 = (0 -> 3)   [ciclo fund.: 0-3-2-1-0]
      c_2 = e_7 = (1 -> 4)   [ciclo fund.: 1-4-3-2-1]
      c_3 = e_8 = (2 -> 5)   [ciclo fund.: 2-5-4-3-2]
    """
    edges = [(i, (i + 1) % 6) for i in range(6)] + [(0, 3), (1, 4), (2, 5)]
    edge_vec = [
        (0, 0, 0, 0),  # 0->1 (T)
        (0, 0, 0, 0),  # 1->2 (T)
        (0, 0, 0, 0),  # 2->3 (T)
        (0, 0, 0, 0),  # 3->4 (T)
        (0, 0, 0, 0),  # 4->5 (T)
        (1, 0, 0, 0),  # 5->0 (c0)
        (0, 1, 0, 0),  # 0->3 (c1)
        (0, 0, 1, 0),  # 1->4 (c2)
        (0, 0, 0, 1),  # 2->5 (c3)
    ]
    return edges, edge_vec


def compute_C6_action_on_H1(N: int):
    """
    Calcula la matriz exacta M_s ∈ GL(4, Z_N) y los cociclos (vectores de traslación) de los
    levantamientos de s = (+1) y t = (+3) en Aut(Γ_N) sobre V(Γ_N) = Z_6 × Z_N^4!

    Cómo se levanta un automorfismo sigma de K_{3,3} a Γ_N:
      Fijamos sigma_tilde(0, 0) = (sigma(0), 0).
      Para cualquier otro vértice (v, a), caminamos por el árbol T de 0 a v (voltaje 0) y luego
      aplicamos el homomorfismo inducido sigma_* en H_1(K_{3,3}; Z_N):
        sigma_tilde(v, a) = (sigma(v), M_sigma * a + b_sigma(v))  (mod N)
      donde b_sigma(v) es la suma de edge_vec a lo largo de la imagen sigma(camino_T(0 -> v))!
      ¡Verificamos DIRECTAMENTE que sigma_tilde preserva TODAS las aristas de Γ_N!
    """
    edges, edge_vec = build_K33()

    # Mapa de paso dirigido (u, v) -> vector en Z^4
    step_vec: Dict[Tuple[int, int], Tuple[int, int, int, int]] = {}
    for (u, v), ev in zip(edges, edge_vec):
        step_vec[(u, v)] = ev
        step_vec[(v, u)] = tuple(-c for c in ev)

    def path_T(v: int) -> List[int]:
        """Camino en el árbol T de 0 a v: [0, 1, ..., v]."""
        return list(range(v + 1))

    def walk_hom(vs: List[int]) -> Tuple[int, int, int, int]:
        acc = [0, 0, 0, 0]
        for i in range(len(vs) - 1):
            sv = step_vec[(vs[i], vs[i + 1])]
            for k in range(4):
                acc[k] = (acc[k] + sv[k]) % N
        return tuple(acc)

    # Ciclos fundamentales c_0, c_1, c_2, c_3 (cerrados en 0):
    fund_cycles = [
        [0, 1, 2, 3, 4, 5, 0],        # c0 = e_5 = (5->0)
        [0, 3, 2, 1, 0],              # c1 = e_6 = (0->3)
        [0, 1, 4, 3, 2, 1, 0],        # c2 = path_T(1) + (1->4) + path_T(4)^{-1}
        [0, 1, 2, 5, 4, 3, 2, 1, 0],  # c3 = path_T(2) + (2->5) + path_T(5)^{-1}
    ]
    # Verificar que los ciclos fundamentales dan la base estándar e_0..e_3
    for j, cyc in enumerate(fund_cycles):
        exp = tuple(1 if k == j else 0 for k in range(4))
        assert walk_hom(cyc) == exp, f"Ciclo fundamental {j} dio {walk_hom(cyc)}"

    def build_lift(sigma_fn):
        """
        Devuelve (M_cols, b_map) donde:
          - M[i][j] = coordenada i de sigma_*(c_j) mod N  (matriz 4x4)
          - b_map[v] = homología de sigma(path_T(v)) mod N
        Fórmula del levantamiento: sigma_tilde(v, a) = (sigma(v), M*a + b_map[v] mod N).
        """
        M_cols = [walk_hom([sigma_fn(u) for u in cyc]) for cyc in fund_cycles]
        M = [[M_cols[j][i] for j in range(4)] for i in range(4)]
        b_map = [walk_hom([sigma_fn(u) for u in path_T(v)]) for v in range(6)]
        # Verificar propiedad de automorfismo sobre TODAS las aristas dirigidas (u -> v) y base de a!
        def apply_M(a):
            return tuple(sum(M[i][j] * a[j] for j in range(4)) % N for i in range(4))

        for (u, v), ev in step_vec.items():
            # Arista en Γ_N: (u, a) -- (v, a + ev)
            # Imágenes: (su, Ma + bu) y (sv, Ma + M*ev + bv)
            # Debe coincidir con la arista en Γ_N de su a sv, que suma step_vec[(su, sv)]!
            su, sv = sigma_fn(u), sigma_fn(v)
            ev_img = step_vec[(su, sv)]
            Mev = apply_M(ev)
            for k in range(4):
                lhs = (b_map[u][k] + ev_img[k]) % N
                rhs = (Mev[k] + b_map[v][k]) % N
                assert lhs == rhs, f"¡Levantamiento NO preserva arista ({u},{v})!"
        return M, b_map

    # sigma(v) = (v + 1) mod 6 (generador de C_6)
    M_s, b_s = build_lift(lambda v: (v + 1) % 6)
    return M_s, b_s, edges, edge_vec, step_vec


def build_explicit_metabelian_group(N: int):
    """
    Construye el grupo de levantamientos G_tilde = Lift(C_6) <= Aut(Γ_N) de orden 6 * N^4
    EXPLÍCITAMENTE como transformaciones afines en Z_6 × Z_N^4:
      Cada elemento g ∈ G_tilde tiene la forma única (k, c) con k ∈ Z_6, c ∈ Z_N^4,
      actuando sobre un vértice (v, a) ∈ Z_6 × Z_N^4 por:
        (k, c) · (v, a) = ((v + k) % 6,  M^k * a + b_k(v) + c  mod N)
      donde (1, 0) es el levantamiento s_tilde de (+1) que fija el origen de homología en 0->1,
      y (0, c) es la transformación de cubrimiento (traslación de la fibra) por c ∈ Z_N^4!

    Comprobamos:
    - Composición cerrada y ley de grupo explícita sobre los pares (k, c) ∈ Z_6 × Z_N^4!
    - ¡Resulta ser un producto semidirecto/extensión explícita con cociclo explícito en Z_N^4!
    - Calculamos los 3 elementos vecinos de la identidad (0, (0,0,0,0)) en Γ_N y los elementos
      únicos x_tilde, x_tilde^{-1}, t_tilde ∈ G_tilde que envían (0,0) a esos 3 vecinos!
    - Verificamos directamente que Cay(G_tilde, {x_tilde, x_tilde^{-1}, t_tilde}) ES IDÉNTICO a Γ_N!
    """
    M, b1, edges, edge_vec, step_vec = compute_C6_action_on_H1(N)

    def mat_vec(A, v):
        return tuple(sum(A[i][j] * v[j] for j in range(4)) % N for i in range(4))

    def mat_mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) % N for j in range(4)] for i in range(4)]

    # Calcular potencias M^k y desplazamientos b_k(v) para k = 0..6 aplicando s_tilde k veces:
    # s_tilde(v, a) = ((v+1)%6, M*a + b1[v])
    # s_tilde^k(v, a) = ((v+k)%6, M^k * a + b_k[v])
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    M_pow = [I4]
    b_pow = [[(0, 0, 0, 0) for _ in range(6)]]
    for k in range(1, 7):
        M_prev = M_pow[-1]
        b_prev = b_pow[-1]
        M_new = mat_mul(M, M_prev)
        b_new = []
        for v in range(6):
            # s_tilde( (v+k-1)%6, M_prev*a + b_prev[v] ) = ( (v+k)%6, M*M_prev*a + M*b_prev[v] + b1[(v+k-1)%6] )
            mb = mat_vec(M, b_prev[v])
            b1_u = b1[(v + k - 1) % 6]
            b_new.append(tuple((mb[i] + b1_u[i]) % N for i in range(4)))
        M_pow.append(M_new)
        b_pow.append(b_new)

    # Verificar que M^6 = I_4 (acción de C_6 sobre H_1(K_{3,3}; Z_N)!)
    assert M_pow[6] == I4, f"¡M^6 != I! M^6 = {M_pow[6]}"
    # Cociclo de la extensión: s_tilde^6(v, a) = (v, a + z_6) donde z_6 = b_pow[6][0] constante en v!
    z6 = b_pow[6][0]
    for v in range(6):
        assert b_pow[6][v] == z6, f"b_pow[6] no es constante en v: {b_pow[6]}"

    # Comprobar que s_tilde^k · (0, c) = (k, M^k * c) y hallar la ley de multiplicación exacta en G_tilde:
    # Representamos cada elemento de G_tilde de forma ÚNICA por la imagen del vértice base (0, 0):
    # ¡(k, c) envía (0, 0) a (k, b_pow[k][0] + c)!
    # Mejor aún: definimos el elemento g = [k, d] (k ∈ Z_6, d ∈ Z_N^4) como el ÚNICO elemento de G_tilde
    # que envía (0, 0) -> (k, d), es decir:
    #   g(v, a) = ( (v+k)%6, M^k * a + b_pow[k][v] - b_pow[k][0] + d  mod N )!
    def apply_g(g, vert):
        k, d = g
        v, a = vert
        Ma = mat_vec(M_pow[k], a)
        bk_v = b_pow[k][v]
        bk_0 = b_pow[k][0]
        return ((v + k) % 6, tuple((Ma[i] + bk_v[i] - bk_0[i] + d[i]) % N for i in range(4)))

    # Multiplicación en G_tilde (composición de automorfismos: (g1 * g2)(x) = g1(g2(x))):
    # ¡El único elemento que envía (0,0) a g1(g2(0,0))!
    def g_mul(g1, g2):
        return apply_g(g1, g2)

    id_g = (0, (0, 0, 0, 0))

    # Verificar que g_mul es asociativa, tiene identidad y coincide con composición real de automorfismos
    # en 200 tripletas aleatorias (y verificar que el conmutador cae en A = {(0, d)})!
    import random
    rng = random.Random(99)
    for _ in range(100):
        g1 = (rng.randrange(6), tuple(rng.randrange(N) for _ in range(4)))
        g2 = (rng.randrange(6), tuple(rng.randrange(N) for _ in range(4)))
        g3 = (rng.randrange(6), tuple(rng.randrange(N) for _ in range(4)))
        assert g_mul(g_mul(g1, g2), g3) == g_mul(g1, g_mul(g2, g3)), "¡No asociativa!"
        # Verificar acción real: apply_g(g1*g2, x) == apply_g(g1, apply_g(g2, x))
        x = (rng.randrange(6), tuple(rng.randrange(N) for _ in range(4)))
        assert apply_g(g_mul(g1, g2), x) == apply_g(g1, apply_g(g2, x)), "¡Acción inconsistente!"

    def g_inv(g):
        k, d = g
        nk = (-k) % 6
        # Queremos g_mul(g, g_inv) == id_g: (0, 0) = g(nk, d_inv)
        # g(nk, d_inv) = (0, M^k * d_inv + b_pow[k][nk] - b_pow[k][0] + d) = (0, 0)
        # => d_inv = M^{nk} * (b_pow[k][0] - b_pow[k][nk] - d)
        bk_0 = b_pow[k][0]
        bk_nk = b_pow[k][nk]
        rhs = tuple((bk_0[i] - bk_nk[i] - d[i]) % N for i in range(4))
        d_inv = mat_vec(M_pow[nk], rhs)
        res = (nk, d_inv)
        assert g_mul(g, res) == id_g and g_mul(res, g) == id_g
        return res

    # Verificar que A = {(0, d) : d ∈ Z_N^4} es normal y ABELIANO, y G_tilde / A ≅ C_6 (abeliano) => METABELIANO!
    for _ in range(50):
        a1 = (0, tuple(rng.randrange(N) for _ in range(4)))
        a2 = (0, tuple(rng.randrange(N) for _ in range(4)))
        assert g_mul(a1, a2) == g_mul(a2, a1), "¡A no es abeliano!"
        g = (rng.randrange(6), tuple(rng.randrange(N) for _ in range(4)))
        conj = g_mul(g_mul(g, a1), g_inv(g))
        assert conj[0] == 0, "¡A no es normal!"
        # Todo conmutador [g1, g2] cae en A (primera coordenada 0)!
        g2 = (rng.randrange(6), tuple(rng.randrange(N) for _ in range(4)))
        comm = g_mul(g_mul(g_inv(g), g_inv(g2)), g_mul(g, g2))
        assert comm[0] == 0, "¡Conmutador fuera de A!"

    # Encontrar los 3 generadores S_tilde = vecinos de (0, (0,0,0,0)) en Γ_N!
    # En Γ_N, los 3 vecinos de (0, 0) son:
    #   (1, step_vec[(0,1)]) = (1, (0,0,0,0))
    #   (5, step_vec[(0,5)]) = (5, (-1,0,0,0) mod N)
    #   (3, step_vec[(0,3)]) = (3, (0,1,0,0) mod N)
    x_gen = (1, tuple(c % N for c in step_vec[(0, 1)]))
    x_inv_cand = (5, tuple(c % N for c in step_vec[(0, 5)]))
    t_gen = (3, tuple(c % N for c in step_vec[(0, 3)]))

    # ¡COMPROBACIÓN CRÍTICA DE SABIDUSSI!:
    # En Cay(G_tilde, S_tilde), las aristas son g -- g * s (multiplicación a derecha, porque
    # G_tilde actúa a izquierda preservando aristas de Γ_N: g(0) -- g(s(0)) = (g*s)(0)!).
    # Por lo tanto S_tilde debe ser SIMÉTRICO: g_inv(x_gen) == x_inv_cand y g_inv(t_gen) == t_gen!
    assert g_inv(x_gen) == x_inv_cand, f"x_inv no coincide: {g_inv(x_gen)} vs {x_inv_cand}"
    assert g_inv(t_gen) == t_gen, f"t_gen no es involución: t^2 = {g_mul(t_gen, t_gen)}"

    S_tilde = [x_gen, x_inv_cand, t_gen]

    # Comprobar orden de x_gen y t_gen
    cur = x_gen
    ord_x = 1
    while cur != id_g:
        cur = g_mul(cur, x_gen)
        ord_x += 1
    assert g_mul(t_gen, t_gen) == id_g

    # Comprobar que Cay(G_tilde, S_tilde) es IDÉNTICO (como grafo etiquetado sobre Z_6 × Z_N^4) a Γ_N!
    # Para todo vértice g = (v, a): los 3 vecinos en Cay(G_tilde, S_tilde) son {g*s : s ∈ S_tilde},
    # y los 3 vecinos en Γ_N son {(w, (a + step_vec[(v,w)]) mod N) : w vecino de v en K_{3,3}}!
    k33_nbs = {v: [w for (u, w) in step_vec if u == v] for v in range(6)}
    total_v = 6 * (N ** 4)
    # Verificar en TODOS los 6*N^4 vértices (son solo 3750 para N=5!)
    all_verts = [(v, a) for v in range(6) for a in itertools.product(range(N), repeat=4)]
    assert len(all_verts) == total_v
    for g in all_verts:
        cay_nbs = {g_mul(g, s) for s in S_tilde}
        v, a = g
        cov_nbs = {(w, tuple((a[i] + step_vec[(v, w)][i]) % N for i in range(4))) for w in k33_nbs[v]}
        assert cay_nbs == cov_nbs, f"¡Discrepancia Cay vs Γ_N en {g}!"

    # Verificar conectividad (equivalente a <S_tilde> = G_tilde!) por BFS desde id_g
    dist = {id_g: 0}
    q = deque([id_g])
    while q:
        u = q.popleft()
        du = dist[u]
        for s in S_tilde:
            w = g_mul(u, s)
            if w not in dist:
                dist[w] = du + 1
                q.append(w)
    assert len(dist) == total_v, f"¡S_tilde no genera todo G_tilde! |<S>|={len(dist)} < {total_v}"

    return {
        "N": N,
        "order": total_v,
        "M": M,
        "z6": z6,
        "x_gen": x_gen,
        "t_gen": t_gen,
        "ord_x": ord_x,
        "S_tilde": S_tilde,
        "g_mul": g_mul,
        "id_g": id_g,
        "dist": dist,
    }


def find_min_pow2_cycle_cayley(G_info, lengths=(4, 8, 16, 32)):
    """
    Búsqueda EXHAUSTIVA independiente en Cay(G_tilde, S_tilde) desde e = id_g
    (como es un grafo de Cayley, es vértice-transitivo -> basta buscar ciclos por e!).
    Usa poda exacta por distancias BFS `dist` (si dist[u] > rem, podar).
    Devuelve (L_min, palabra_en_S) verificada por multiplicación directa en G_tilde.
    """
    g_mul = G_info["g_mul"]
    id_g = G_info["id_g"]
    S = G_info["S_tilde"]  # [x, x^-1, t]
    dist = G_info["dist"]
    names = ["x", "X", "t"]
    inv_idx = {0: 1, 1: 0, 2: 2}

    # Precomputar vecinos por vértice para máxima velocidad (en grafo de 3750 vértices!)
    # Primero probar cada largo L en orden creciente
    for target_L in lengths:
        t0 = time.time()
        vis = {id_g}
        word_idx: List[int] = []
        found: Optional[List[int]] = None
        nodes_visited = 0

        def dfs(u, depth, last_i):
            nonlocal found, nodes_visited
            if found is not None:
                return
            nodes_visited += 1
            rem = target_L - depth
            if rem == 1:
                # ¿Algún s != inv(last) lleva a id_g?
                for i, s in enumerate(S):
                    if i == inv_idx[last_i]:
                        continue
                    if g_mul(u, s) == id_g:
                        word_idx.append(i)
                        found = list(word_idx)
                        word_idx.pop()
                        return
                return
            for i, s in enumerate(S):
                if i == inv_idx[last_i]:
                    continue
                w = g_mul(u, s)
                if w in vis:
                    continue
                if dist[w] > rem - 1:
                    continue
                vis.add(w)
                word_idx.append(i)
                dfs(w, depth + 1, i)
                word_idx.pop()
                vis.remove(w)
                if found is not None:
                    return

        # Por simetría de inversión de ciclos, aún así probamos TODOS los 3 primeros pasos (0, 1, 2)
        # para no asumir ninguna simetría extra!
        for i0, s0 in enumerate(S):
            w0 = g_mul(id_g, s0)
            vis.add(w0)
            word_idx.append(i0)
            dfs(w0, 1, i0)
            word_idx.pop()
            vis.remove(w0)
            if found is not None:
                # Verificación directa de la palabra en el grupo G_tilde
                cur = id_g
                seen = set()
                for idx_s in found:
                    assert cur not in seen
                    seen.add(cur)
                    cur = g_mul(cur, S[idx_s])
                assert cur == id_g and len(seen) == target_L
                w_str = "".join(names[i] for i in found)
                return target_L, w_str, nodes_visited, round(time.time() - t0, 2)
        print(f"    N={G_info['N']}: sin C_{target_L} (exhaustivo desde e, {nodes_visited} nodos, {time.time() - t0:.2f}s)")
    return None


def test_order_750_quotient():
    """
    Bonus: en F_5^4, el ciclo c_0 = (1,0,0,0) (el 6-ciclo 0-1-2-3-4-5-0) es FIJADO por C_6!
    ¿Qué pasa si cocientamos por el subespacio invariante <c_0> ≅ F_5?
    Obtenemos un grupo metabeliano de orden 6 * 5^3 = 750: F_5^3 ⋊ C_6 (cubrimiento de K_{3,3}
    con L = Z*(1,0,0,0) + 5*Z^4)! ¿Cuál es su menor ciclo 2^k?
    """
    # En Γ_5 módulo c_0 = (1,0,0,0), simplemente proyectamos las coordenadas 1, 2, 3 mod 5!
    # Comprobar que c_0 = (1,0,0,0) es invariante bajo M:
    info5 = build_explicit_metabelian_group(5)
    M = info5["M"]
    col0 = [M[i][0] for i in range(4)]
    print(f"\n[Bonus] Imagen de c_0=(1,0,0,0) bajo M mod 5: {col0}")
    if col0 == [1, 0, 0, 0]:
        # Construir el cociente de orden 750 = 6 * 5^3 directamente proyectando d -> d[1:]!
        g_mul5 = info5["g_mul"]
        def proj(g): return (g[0], g[1][1:])
        def lift(q): return (q[0], (0,) + q[1])
        def q_mul(q1, q2): return proj(g_mul5(lift(q1), lift(q2)))
        id_q = (0, (0, 0, 0))
        S_q = [proj(s) for s in info5["S_tilde"]]
        # Verificar buena definición de cociente (que el núcleo <c_0> sea normal)
        for s in info5["S_tilde"]:
            assert proj(g_mul5(s, (0, (1, 0, 0, 0)))) == proj(s)
        # BFS + búsqueda exhaustiva
        dist = {id_q: 0}
        dq = deque([id_q])
        while dq:
            u = dq.popleft()
            for s in S_q:
                w = q_mul(u, s)
                if w not in dist:
                    dist[w] = dist[u] + 1
                    dq.append(w)
        assert len(dist) == 750
        res = find_min_pow2_cycle_cayley({"N": "5 (coc. 750)", "g_mul": q_mul, "id_g": id_q, "S_tilde": S_q, "dist": dist})
        print(f"  Cociente F_5^3 ⋊ C_6 (orden 750): menor 2^k = {res[0]}, palabra = {res[1]}")


def main():
    print("=" * 78)
    print("AUDITORÍA INDEPENDIENTE DE R5 (AGUDEZA 32 EN METABELIANO DE ORDEN 3750)")
    print("=" * 78)
    for N in (2, 3, 4, 5):
        t0 = time.time()
        info = build_explicit_metabelian_group(N)
        print(f"\n[N={N}] Grupo metabeliano explícito G_tilde = (Z_{N})^4 · C_6, |G_tilde| = {info['order']}:")
        print(f"  Matriz M de +1 sobre H_1(K3,3; Z_{N}): {info['M']}")
        print(f"  Cociclo z6 = s^6 en (Z_{N})^4: {info['z6']} | ord(x_tilde) = {info['ord_x']}, ord(t_tilde) = 2")
        print(f"  Verificado Cay(G_tilde, {{x, x^-1, t}}) == Γ_{N} en TODOS los {info['order']} vértices! ({time.time()-t0:.2f}s)")
        L, w_str, nds, dt = find_min_pow2_cycle_cayley(info)
        print(f"  => Menor ciclo 2^k EXACTO en Cay(G_tilde, S_tilde): C_{L} (en {dt}s, {nds} nodos)")
        print(f"     Certificado explícito C_{L}: {w_str}")
        if N == 5:
            assert L == 32, f"¡Esperábamos 32 para N=5, salió {L}!"

    test_order_750_quotient()
    print("\n=== AUDITORÍA INDEPENDIENTE DE R5 COMPLETADA CON ÉXITO ===")


if __name__ == "__main__":
    main()
