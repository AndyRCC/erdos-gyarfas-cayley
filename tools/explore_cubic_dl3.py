"""
explore_cubic_dl3.py — Systematic exploration of cubic Cayley graphs (types III and IT) of non-abelian metabelian groups:
which ones contain handcuffs whose lifting lemma gives a bound <= 128.
"""
import json
import os
import random
import time
from collections import Counter, defaultdict, deque

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Grupo:
    """Grupo finito por tabla de multiplicar 0..n-1 (0 = identidad)."""
    def __init__(self, tab, nombre=""):
        self.tab = tab
        self.n = len(tab)
        self.nombre = nombre
        self.inv = [next(j for j in range(self.n) if tab[i][j] == 0) for i in range(self.n)]
        self._der = None

    @classmethod
    def desde_perms(cls, gens, nombre=""):
        d = len(gens[0])
        e = tuple(range(d))
        gs = [tuple(v - 1 for v in g) for g in gens]
        elems = [e]
        idx = {e: 0}
        k = 0
        while k < len(elems):
            a = elems[k]
            for g in gs:
                b = tuple(g[a[i]] for i in range(d))
                if b not in idx:
                    idx[b] = len(elems)
                    elems.append(b)
            k += 1
        n = len(elems)
        tab = [[0] * n for _ in range(n)]
        for i, a in enumerate(elems):
            for j, b in enumerate(elems):
                tab[i][j] = idx[tuple(b[a[t]] for t in range(d))]
        return cls(tab, nombre)

    @classmethod
    def diedrico_gen(cls, mods, nombre=""):
        """Dih(Z/m1 x Z/m2 x ...) = B rtimes C_2 con inversión."""
        from itertools import product
        B = list(product(*[range(m) for m in mods]))
        elems = [(b, s) for b in B for s in (0, 1)]
        idx = {x: i for i, x in enumerate(elems)}
        n = len(elems)
        tab = [[0] * n for _ in range(n)]
        for i, (b1, s1) in enumerate(elems):
            for j, (b2, s2) in enumerate(elems):
                if s1 == 0:
                    nb = tuple((x + y) % m for x, y, m in zip(b1, b2, mods))
                else:
                    nb = tuple((x - y) % m for x, y, m in zip(b1, b2, mods))
                tab[i][j] = idx[(nb, s1 ^ s2)]
        return cls(tab, nombre or f"Dih({'x'.join(map(str, mods))})")

    @classmethod
    def agl1(cls, p):
        """AGL(1, p) = F_p rtimes F_p^*."""
        elems = [(a, b) for a in range(1, p) for b in range(p)]
        idx = {x: i for i, x in enumerate(elems)}
        n = len(elems)
        tab = [[0] * n for _ in range(n)]
        for i, (a1, b1) in enumerate(elems):
            for j, (a2, b2) in enumerate(elems):
                tab[i][j] = idx[((a1 * a2) % p, (a1 * b2 + b1) % p)]
        return cls(tab, f"AGL(1,{p})")

    def generado(self, gs):
        vis = {0}
        st = [0]
        tab = self.tab
        while st:
            a = st.pop()
            for g in gs:
                b = tab[a][g]
                if b not in vis:
                    vis.add(b)
                    st.append(b)
        return vis

    def derivado(self):
        if self._der is not None:
            return self._der
        n, tab, inv = self.n, self.tab, self.inv
        conm = set()
        for a in range(n):
            ia = inv[a]
            for b in range(n):
                conm.add(tab[tab[ia][inv[b]]][tab[a][b]])
        self._der = self.generado(list(conm))
        return self._der

    def orden(self, g):
        c, k = g, 1
        while c != 0:
            c = self.tab[c][g]
            k += 1
        return k


def clasificar_cociente_cubico(G, S, tipo):
    """Clasifica Q = K / K' y el multigrafo Y = Cay(Q, S_bar)."""
    A = G.derivado()
    if any(s in A for s in S):
        return "A1(S∩K'≠∅)"
    # Construir clases laterales de A
    coset = {}
    cid = 0
    for g in range(G.n):
        if g not in coset:
            for a in A:
                coset[G.tab[g][a]] = cid
            cid += 1
    q_size = cid
    if tipo == "III":
        imgs = [coset[s] for s in S]
        distinct = len(set(imgs))
        if q_size == 2:
            return "III:theta3"
        elif q_size == 4:
            return "III:C4(2,1)" if distinct == 2 else "III:K4"
        elif q_size == 8:
            return "III:Q3"
        return f"III:Q{q_size}_d{distinct}"
    else:
        # tipo IT: S = [x, x^-1, t]
        x, xi, t = S
        cx, cxi, ct = coset[x], coset[xi], coset[t]
        # orden de x_bar en Q
        cur, d = x, 1
        while cur not in A:
            cur = G.tab[cur][x]
            d += 1
        if d == 2:
            return "IT:theta3" if cx == ct else "IT:C4(2,1)"
        # ver si t_bar in <x_bar>
        sub = set()
        cur = 0
        for _ in range(d):
            sub.add(coset[cur])
            cur = G.tab[cur][x]
        if ct in sub:
            return f"IT:M{d}" if d <= 10 else "IT:M>=12"
        else:
            return f"IT:P{d}" if d <= 5 else "IT:P>=6"


def ciclos_simples_por_e(G, S, L, max_cycles=2000):
    """Devuelve lista de (mask, exit_nbr) de ciclos simples de largo L por 0 en Cay(G, S) cúbico.
    Solo guarda una orientación por ciclo no dirigido (canonizando por segundo vértice < último)."""
    tab = G.tab
    S_list = list(S)
    out = []
    # path = [0, v1, ..., v_{L-1}]
    def dfs(v, prof, mask, v1):
        if len(out) >= max_cycles:
            return
        for s in S_list:
            w = tab[v][s]
            if prof == L - 1:
                if w == 0 and v1 < v:
                    # encontrar el vecino único de 0 fuera de {v1, v}
                    ex = None
                    for s0 in S_list:
                        u0 = tab[0][s0]
                        if u0 != v1 and u0 != v:
                            ex = u0
                            break
                    out.append((mask, ex))
            else:
                bit = 1 << w
                if not (mask & bit):
                    dfs(w, prof + 1, mask | bit, v1)

    for s1 in S_list:
        v1 = tab[0][s1]
        dfs(v1, 1, 1 | (1 << v1), v1)
    return out


def trasladar_mascara(G, mask, g):
    """Traslada a izquierda el conjunto de vértices `mask` por g."""
    res = 0
    row = G.tab[g]
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        res |= 1 << row[v]
        m ^= lsb
    return res


def buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128):
    """Busca esposas iguales (Lema I) y desiguales (Lema I') en Cay(G, S) cúbico.
    Devuelve dict con:
      - min_cycle: menor 2^k en {4, 8, 16, 32} (o None si >32)
      - best_equal: (bound, L, b, is_pure_trans) o None
      - best_unequal: (bound, L1, L2, b) o None
    """
    n = G.n
    tab = G.tab
    adj = [[tab[v][s] for s in S] for v in range(n)]

    # 1. Precomputar ciclos de largo 4, 8, 16 por e
    cycs_e = {}
    min_cyc = None
    for L in (4, 8, 16):
        if L > max_L_ciclo or L > n:
            cycs_e[L] = []
            continue
        cs = ciclos_simples_por_e(G, S, L, max_cycles=300 if L == 16 else 1000)
        cycs_e[L] = cs
        if cs and min_cyc is None:
            min_cyc = L

    # Precomputar diccionarios lazy de ciclos en cada vértice v
    cycs_at_cache = {}

    def get_cycs_at(L, v):
        key = (L, v)
        if key not in cycs_at_cache:
            # evitar construirlo si no hay ciclos de largo L
            base = cycs_e[L]
            if not base:
                cycs_at_cache[key] = []
            else:
                cycs_at_cache[key] = [trasladar_mascara(G, m, v) for (m, _) in base]
        return cycs_at_cache[key]

    def existe_esposa(L1, L2, b):
        """Busca C1 (largo L1) por 0, puente simple B de largo b desde 0 hasta v,
        y C2 (largo L2) por v disjunto de C1 y B\\{v}.
        Devuelve (True, pure_trans) o (False, False)."""
        if not cycs_e[L1] or not cycs_e[L2]:
            return False, False
        if L1 + L2 + b - 1 > n:
            return False, False

        # Acotar ciclos de partida si hay muchos para velocidad
        c1_list = cycs_e[L1][:40]
        # Para b grande (e.g. b >= 12), limitar nodos DFS
        for idx_c1, (m1, ex) in enumerate(c1_list):
            if ex is None:
                continue
            if m1 & (1 << ex):
                continue
            # DFS de caminos simples de largo b empezando en 0 -> ex (ya paso 1)
            # Evita todos los vértices de m1 (incluido 0).
            # Guardamos si hallamos esposa; si L1 == L2 preferimos saber si existe pure_trans.
            nodes_visited = [0]
            limit_nodes = 4000 if b <= 12 else 8000

            def dfs_b(v, step, used_mask):
                if step == b:
                    # v es el extremo final de B; C2 pasa por v y debe cumplir (m2 & used_mask) == (1 << v)
                    # En realidad used_mask contiene m1 y todos los vértices de B incluido v.
                    bit_v = 1 << v
                    if L1 == L2:
                        # Probar primero traslación pura v * C1 (rápido!)
                        m2_pure = trasladar_mascara(G, m1, v)
                        if (m2_pure & used_mask) == bit_v:
                            return (True, True)
                    for m2 in get_cycs_at(L2, v):
                        if (m2 & used_mask) == bit_v:
                            return (True, False)
                    return None
                nodes_visited[0] += 1
                if nodes_visited[0] > limit_nodes:
                    return None
                for w in adj[v]:
                    bit_w = 1 << w
                    if not (used_mask & bit_w):
                        res = dfs_b(w, step + 1, used_mask | bit_w)
                        if res is not None:
                            return res
                return None

            res = dfs_b(ex, 1, m1 | (1 << ex))
            if res is not None:
                return res
        return False, False

    # Esposas iguales (Lema I): bound = 4 * (L + b)
    equal_specs = [
        (32, 4, 4),
        (64, 4, 12),
        (64, 8, 8),
        (128, 4, 28),
        (128, 8, 24),
        (128, 16, 16),
    ]
    best_equal = None
    for bound, L, b in equal_specs:
        if bound > max_bound:
            continue
        ok, pure = existe_esposa(L, L, b)
        if ok:
            best_equal = (bound, L, b, pure)
            break

    # Esposas desiguales (Lema I'): bound = 2 * (L1 + L2 + 2b)
    unequal_specs = [
        (32, 4, 8, 2),
        (64, 4, 8, 10),
        (64, 4, 16, 6),
        (64, 8, 16, 4),
        (128, 4, 8, 26),
        (128, 4, 16, 22),
        (128, 8, 16, 20),
    ]
    best_unequal = None
    for bound, L1, L2, b in unequal_specs:
        if bound > max_bound:
            continue
        if best_equal is not None and bound >= best_equal[0]:
            break
        ok, _ = existe_esposa(L1, L2, b)
        if ok:
            best_unequal = (bound, L1, L2, b)
            break

    return {
        "min_cyc": min_cyc,
        "best_equal": best_equal,
        "best_unequal": best_unequal,
    }


def muestrear_conjuntos_cubicos(G, max_IT=6, max_III=6, rng=None):
    """Muestrea conjuntos generadores S cúbicos de tipo IT y tipo III en G."""
    if rng is None:
        rng = random.Random(12345)
    n = G.n
    invs = [g for g in range(1, n) if G.tab[g][g] == 0]
    non_invs = [g for g in range(1, n) if G.tab[g][g] != 0 and g < G.inv[g]]

    out = []
    # Tipo IT: {x, x^-1, t}
    if invs and non_invs:
        pares = [(x, t) for x in non_invs for t in invs]
        rng.shuffle(pares)
        got = 0
        seen_S = set()
        for x, t in pares:
            if len(G.generado([x, t])) == n:
                key = frozenset((x, G.inv[x], t))
                if key not in seen_S:
                    seen_S.add(key)
                    out.append(("IT", (x, G.inv[x], t)))
                    got += 1
                    if got >= max_IT:
                        break
    # Tipo III: {a, b, c}
    if len(invs) >= 3:
        # Muestrear ternas de involuciones
        got = 0
        seen_S = set()
        tries = min(400, len(invs) * (len(invs) - 1) * (len(invs) - 2) // 6)
        if len(invs) <= 15:
            ternas = []
            for i in range(len(invs)):
                for j in range(i + 1, len(invs)):
                    for k in range(j + 1, len(invs)):
                        ternas.append((invs[i], invs[j], invs[k]))
            rng.shuffle(ternas)
            for a, b, c in ternas:
                if len(G.generado([a, b, c])) == n:
                    out.append(("III", (a, b, c)))
                    got += 1
                    if got >= max_III:
                        break
        else:
            for _ in range(tries):
                a, b, c = sorted(rng.sample(invs, 3))
                key = (a, b, c)
                if key in seen_S:
                    continue
                seen_S.add(key)
                if len(G.generado([a, b, c])) == n:
                    out.append(("III", (a, b, c)))
                    got += 1
                    if got >= max_III:
                        break
    return out


def probar_cubrimientos_aleatorios(G, S, n_pruebas=20, mod=5, rng=None):
    """Prueba cubrimientos abelianos aleatorios Z^beta / mod Z^beta del grafo Cay(G, S)
    y mide el menor ciclo 2^k encontrado (hasta 64)."""
    if rng is None:
        rng = random.Random(777)
    n = G.n
    tab = G.tab
    # Construir aristas no dirigidas y árbol generador
    edges = []
    edge_id = {}
    for u in range(n):
        for s in S:
            v = tab[u][s]
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in edge_id:
                edge_id[(a, b)] = len(edges)
                edges.append((a, b))
    # BFS spanning tree
    parent = {0: None}
    q = deque([0])
    tree_edges = set()
    while q:
        u = q.popleft()
        for s in S:
            v = tab[u][s]
            if v not in parent:
                parent[v] = u
                a, b = (u, v) if u < v else (v, u)
                tree_edges.add(edge_id[(a, b)])
                q.append(v)
    cotree = [i for i in range(len(edges)) if i not in tree_edges]
    beta = len(cotree)

    # Verificar ciclos en cubrimientos aleatorios Z/mod^dim (dim = 2 o 3)
    worst = 0
    dim = 3
    for _ in range(n_pruebas):
        vol = {}
        for eid in cotree:
            vol[eid] = tuple(rng.randrange(mod) for _ in range(dim))
        # BFS/DFS desde (0, (0,0,0)) buscando menor 2^k en {4, 8, 16, 32, 64}
        # Mejor: buscar ciclos simples por (0, (0,0,0)) en el grafo cubierto mediante meet-in-the-middle
        # para 4, 8, 16, 32; o DFS acotado.
        def step_cov(u, h, s):
            v = tab[u][s]
            a, b = (u, v) if u < v else (v, u)
            eid = edge_id[(a, b)]
            if eid not in vol:
                return v, h
            dv = vol[eid]
            if u < v:
                return v, tuple((x + y) % mod for x, y in zip(h, dv))
            else:
                return v, tuple((x - y) % mod for x, y in zip(h, dv))

        # Meet-in-the-middle para 4, 8, 16, 32
        init = (0, (0,) * dim)
        found = None
        for target_L in (4, 8, 16, 32):
            half = target_L // 2
            # Guardar caminos simples de largo half desde init (por vértice destino -> lista de conjuntos)
            # Para target_L <= 16 es diminuto (en grado 3: <= 3*2^7 = 384 caminos); para 32: <= 3*2^15 ~ 98k
            if target_L <= 16:
                ends = defaultdict(list)
                def dfs_h(st, depth, vis_set):
                    if depth == half:
                        ends[st].append(frozenset(vis_set))
                        return
                    u, h = st
                    for s in S:
                        nst = step_cov(u, h, s)
                        if nst not in vis_set:
                            vis_set.add(nst)
                            dfs_h(nst, depth + 1, vis_set)
                            vis_set.remove(nst)
                dfs_h(init, 0, {init})
                ok = False
                for st, sets in ends.items():
                    if len(sets) >= 2:
                        # dos caminos que solo comparten init y st
                        for i in range(len(sets)):
                            for j in range(i + 1, len(sets)):
                                if len(sets[i] & sets[j]) == 2:
                                    ok = True
                                    break
                            if ok:
                                break
                    if ok:
                        break
                if ok:
                    found = target_L
                    break
            else:
                # target_L == 32: probar caminatas cerradas de largo 32 con diccionario de prefijos de largo 16
                # (muestreo acotado de 3000 caminos de largo 16)
                ends = defaultdict(list)
                cnt = [0]
                ok = [False]
                def dfs_h32(st, depth, vis_set):
                    if ok[0] or cnt[0] > 4000:
                        return
                    if depth == half:
                        cnt[0] += 1
                        for prev in ends[st]:
                            if len(prev & vis_set) == 2:
                                ok[0] = True
                                return
                        if len(ends[st]) < 5:
                            ends[st].append(frozenset(vis_set))
                        return
                    u, h = st
                    for s in S:
                        nst = step_cov(u, h, s)
                        if nst not in vis_set:
                            vis_set.add(nst)
                            dfs_h32(nst, depth + 1, vis_set)
                            vis_set.remove(nst)
                            if ok[0]:
                                return
                dfs_h32(init, 0, {init})
                if ok[0]:
                    found = 32
                    break
        if found is None:
            found = 999  # >= 32 o 64
        worst = max(worst, found)
    return beta, worst


def main():
    t0 = time.time()
    rng = random.Random(2026)

    # ------------------------------------------------------------------
    # PARTE 1: Los 393 metabelianos 2-generados de orden <= 100
    # ------------------------------------------------------------------
    ruta = os.path.join(RAIZ, "data", "metabelian_2gen_100.jsonl")
    grupos_json = [json.loads(line) for line in open(ruta, encoding="utf-8")]
    print(f"Cargados {len(grupos_json)} grupos metabelianos 2-gen de orden <= 100.")

    stats_tipo = Counter()
    stats_eq = defaultdict(Counter)
    stats_best = defaultdict(Counter)
    stats_pure = Counter()
    stats_by_Q = defaultdict(Counter)
    sin_esposa_64 = []
    sin_esposa_128 = []
    sin_ninguna_128 = []

    for rec in grupos_json:
        G = Grupo.desde_perms(rec["gens"], f"{rec['nombre']}({rec['orden']})")
        muestras = muestrear_conjuntos_cubicos(G, max_IT=4, max_III=4, rng=rng)
        for tipo, S in muestras:
            stats_tipo[tipo] += 1
            Q_cls = clasificar_cociente_cubico(G, S, tipo)
            res = buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
            eq = res["best_equal"]
            uneq = res["best_unequal"]

            eq_key = f"{eq[0]}:({eq[1]},{eq[2]})" if eq else "NONE"
            stats_eq[tipo][eq_key] += 1
            if eq:
                stats_pure[(tipo, eq[3])] += 1

            # Mejor entre igual y desigual
            b_eq = eq[0] if eq else 9999
            b_un = uneq[0] if uneq else 9999
            best_b = min(b_eq, b_un)
            stats_best[tipo][best_b if best_b < 9999 else "NONE"] += 1
            stats_by_Q[Q_cls][best_b if best_b < 9999 else "NONE"] += 1

            if b_eq > 64:
                sin_esposa_64.append((G.n, G.nombre, tipo, Q_cls, res["min_cyc"], eq, uneq))
            if b_eq > 128:
                sin_esposa_128.append((G.n, G.nombre, tipo, Q_cls, res["min_cyc"], eq, uneq))
            if best_b > 128:
                sin_ninguna_128.append((G.n, G.nombre, tipo, Q_cls, res["min_cyc"], G, S))

    print("\n=== PARTE 1: 393 metabelianos 2-gen orden <= 100 ===")
    print("Total instancias cúbicas:", dict(stats_tipo))
    for tipo in ("IT", "III"):
        print(f"  Tipo {tipo} - esposas iguales (Lema I): {dict(stats_eq[tipo])}")
        print(f"  Tipo {tipo} - mejor cota (I o I'):      {dict(stats_best[tipo])}")
    print("  Traslación pura en Lema I:", dict(stats_pure))
    print("  Desglose por cociente Q = K/K':")
    for qk, cnt in sorted(stats_by_Q.items()):
        print(f"    {qk:<16}: {dict(cnt)}")
    print(f"\n  Casos sin esposa igual <= 64:  {len(sin_esposa_64)}")
    print(f"  Casos sin esposa igual <= 128: {len(sin_esposa_128)}")
    print(f"  Casos sin esposa (I o I') <= 128: {len(sin_ninguna_128)}")
    max_n_no128 = max((x[0] for x in sin_ninguna_128), default=0)
    print(f"  Orden MÁXIMO sin esposa (I o I') <= 128 en orden <= 100: {max_n_no128}")
    resumen_no = Counter((x[0], x[1], x[2], x[3], x[4]) for x in sin_ninguna_128)
    print("  Lista de casos sin esposa (I o I') <= 128 (orden, grupo, tipo, Q, min_cyc -> count):")
    for k, v in sorted(resumen_no.items()):
        print(f"    {k} -> {v}")

    # También listar casos con orden > 16 que fallan <= 64 (pero sí pasan <= 128)
    duros_64 = [x for x in sin_esposa_64 if x[0] > 16]
    print(f"\n  Casos de orden > 16 sin esposa igual <= 64: {len(duros_64)}")
    for x in sorted(duros_64)[:25]:
        print(f"    n={x[0]:<3} {x[1]:<22} {x[2]:<3} {x[3]:<14} minC={x[4]} eq={x[5]} uneq={x[6]}")

    # ------------------------------------------------------------------
    # PARTE 2: Grupos 3-generados de tipo III (Dih(C_m x C_n) y D_n x C_2)
    # ------------------------------------------------------------------
    print("\n=== PARTE 2: Grupos 3-generados de tipo III (Dih(B) con rango 2) ===")
    dih_specs = [(2, 4), (2, 6), (2, 8), (3, 3), (3, 6), (4, 4), (3, 9), (5, 5), (2, 10), (2, 12)]
    stats_3gen = Counter()
    no_3gen = []
    for mods in dih_specs:
        G = Grupo.diedrico_gen(mods)
        muestras = muestrear_conjuntos_cubicos(G, max_IT=0, max_III=8, rng=rng)
        for tipo, S in muestras:
            Q_cls = clasificar_cociente_cubico(G, S, tipo)
            res = buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
            eq, uneq = res["best_equal"], res["best_unequal"]
            best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
            stats_3gen[(Q_cls, best_b if best_b < 9999 else "NONE")] += 1
            if best_b > 64:
                no_3gen.append((G.n, G.nombre, Q_cls, res["min_cyc"], eq, uneq))
    for k, v in sorted(stats_3gen.items(), key=lambda kv: (kv[0][0], str(kv[0][1]))):
        print(f"  {k}: {v}")
    print(f"  Casos 3-gen con best_b > 64: {len(no_3gen)}")
    for x in no_3gen[:15]:
        print("   ", x)

    # ------------------------------------------------------------------
    # PARTE 3: Diédricos D_n (3 <= n <= 25), exhaustivo en R6 (D_19) y AGL(1, p)
    # ------------------------------------------------------------------
    print("\n=== PARTE 3: Diédricos D_n (n=3..25) — tipo III (todas las ternas {s, r^a s, r^b s} con gcd=1) ===")
    import math
    dn_fail_128 = []
    dn_need_128 = []
    for n_d in range(3, 26):
        G = Grupo.diedrico_gen((n_d,), f"D_{n_d}")
        # Elementos (j, 1) son las reflexiones r^j s; fijamos a=0, probamos 1 <= b < c < n_d con gcd(b, c, n_d) = 1
        # En realidad índice de (j, 1) es 2*j + 1
        ternas = []
        for b in range(1, n_d):
            for c in range(b + 1, n_d):
                if math.gcd(math.gcd(b, c), n_d) == 1:
                    # Reducir por inversión j -> -j y escalado? Basta muestrear si hay muchas, exhaustivo hasta n=20
                    ternas.append((1, 2 * b + 1, 2 * c + 1))
        if n_d > 20:
            rng.shuffle(ternas)
            ternas = ternas[:40]
        cnt_dn = Counter()
        for S in ternas:
            res = buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
            eq, uneq = res["best_equal"], res["best_unequal"]
            best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
            cnt_dn[best_b if best_b < 9999 else "NONE"] += 1
            if best_b > 128:
                dn_fail_128.append((n_d, S, res["min_cyc"]))
            elif best_b == 128:
                dn_need_128.append((n_d, S, res["min_cyc"], eq, uneq))
        if "NONE" in cnt_dn or 128 in cnt_dn or n_d in (3, 4, 5, 7, 11, 13, 19, 25):
            print(f"  D_{n_d:<2} (|V|={2*n_d:<2}, {len(ternas):<3} ternas): {dict(cnt_dn)}")

    print(f"  Total ternas D_n (3..25) SIN esposa <= 128: {len(dn_fail_128)}")
    por_nd = Counter((x[0], x[2]) for x in dn_fail_128)
    print(f"  Por (n_d, min_cyc): {dict(sorted(por_nd.items()))}")

    # Prueba en cubrimientos abelianos aleatorios de D_19 (caso R6: {s, rs, r^4 s}) y otros sin esposa!
    print("\n=== PARTE 4: Cubrimientos abelianos aleatorios de casos duros sin esposas ===")
    G19 = Grupo.diedrico_gen((19,), "D_19")
    S19 = (1, 2 * 1 + 1, 2 * 4 + 1)  # s, r s, r^4 s (exactamente R6!)
    res19 = buscar_esposas_cubico(G19, S19, max_L_ciclo=16, max_bound=128)
    beta19, worst19 = probar_cubrimientos_aleatorios(G19, S19, n_pruebas=20, mod=5, rng=rng)
    print(f"  D_19 R6 (s, rs, r^4s): res={res19}, beta={beta19}, peor ciclo en 20 cubrimientos mod 5 = {worst19}")

    # También probar casos sin esposa <= 128 de la Parte 1 (orden <= 100)
    ya_prob = set()
    for n, nom, tipo, Q_cls, minc, G, S in sin_ninguna_128:
        key = (nom, tipo, Q_cls)
        if key in ya_prob:
            continue
        ya_prob.add(key)
        beta, worst = probar_cubrimientos_aleatorios(G, S, n_pruebas=15, mod=5, rng=rng)
        print(f"  {nom:<20} {tipo:<3} {Q_cls:<13} minC={minc} beta={beta:<2} -> peor ciclo en cubr. mod 5 = {worst}")

    # AGL(1, p) en tipo IT
    print("\n=== PARTE 5: AGL(1, p) para p = 5, 7, 11, 13 (tipo IT) ===")
    for p in (5, 7, 11, 13):
        Gp = Grupo.agl1(p)
        ms = muestrear_conjuntos_cubicos(Gp, max_IT=6, max_III=0, rng=rng)
        cnt = Counter()
        for tipo, S in ms:
            res = buscar_esposas_cubico(Gp, S, max_L_ciclo=16, max_bound=128)
            eq, uneq = res["best_equal"], res["best_unequal"]
            best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
            cnt[(clasificar_cociente_cubico(Gp, S, tipo), best_b if best_b < 9999 else "NONE")] += 1
        print(f"  AGL(1,{p}) (|V|={Gp.n}): {dict(cnt)}")

    print(f"\nTiempo total: {time.time() - t0:.1f} s")


if __name__ == "__main__":
    main()
