"""
analyze_cubic_survivors.py — Analyses the cubic metabelian cases without handcuffs found by explore_cubic_dl3.py: how many fall
immediately under Lemma U3, and the structure of the rest.
"""
import json
import math
import os
import random
import sys
from collections import Counter, defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import explore_cubic_dl3 as E
import sharpness_3750 as R5

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def contiene_U3(G, S):
    """Comprueba si Cay(G, S) contiene la ventana U3 de 3 cuadrados disjuntos Q0-Q1-Q2
    (12 vértices, 16 aristas) del Lema U3."""
    n = G.n
    if n < 12:
        return False
    tab = G.tab
    adj = [set(tab[v][s] for s in S) for v in range(n)]
    c4s = []
    for s1 in S:
        v1 = tab[0][s1]
        for s2 in S:
            v2 = tab[v1][s2]
            if v2 == 0:
                continue
            for s3 in S:
                v3 = tab[v2][s3]
                if v3 in (0, v1):
                    continue
                if 0 in adj[v3] and v1 < v3:
                    c4s.append((0, v1, v2, v3))
    if not c4s:
        return False

    def c4_opuestos(u, w, forbid):
        cn = (adj[u] & adj[w]) - forbid - {u, w}
        if len(cn) >= 2:
            cn = list(cn)
            return {u, w, cn[0], cn[1]}
        return None

    for q1 in c4s:
        q1set = set(q1)
        ext = []
        ok = True
        for v in q1:
            ex = [w for w in adj[v] if w not in q1set]
            if len(ex) != 1:
                ok = False
                break
            ext.append(ex[0])
        if not ok or len(set(ext)) < 4:
            continue
        q0 = c4_opuestos(ext[0], ext[2], q1set)
        if q0 is None:
            continue
        q2 = c4_opuestos(ext[1], ext[3], q1set | q0)
        if q2 is not None:
            return True
    return False


def inspeccionar_componente_C4(G, S):
    """Describe cómo se conectan los C4 alrededor de 0 (útil si min_cyc == 4 y falla U3)."""
    n, tab = G.n, G.tab
    adj = [set(tab[v][s] for s in S) for v in range(n)]
    c4s = []
    for s1 in S:
        v1 = tab[0][s1]
        for s2 in S:
            v2 = tab[v1][s2]
            if v2 == 0:
                continue
            for s3 in S:
                v3 = tab[v2][s3]
                if v3 in (0, v1):
                    continue
                if 0 in adj[v3] and v1 < v3:
                    c4s.append((0, v1, v2, v3))
    # Contar cuántos C4 contienen a 0 y cuántas aristas unen Q1 con otros C4
    return len(c4s), len({v for c in c4s for v in c})


def probar_cubrimientos(G, S, n_pruebas=20, mod=5, max_L=32, rng=None):
    """Devuelve distribución del menor ciclo 2^k encontrado en cubrimientos aleatorios (Z/mod)^3."""
    if rng is None:
        rng = random.Random(31415)
    n, tab = G.n, G.tab
    edges, eid_map = [], {}
    for u in range(n):
        for s in S:
            v = tab[u][s]
            a, b = (u, v) if u < v else (v, u)
            if (a, b) not in eid_map:
                eid_map[(a, b)] = len(edges)
                edges.append((a, b))
    par = {0: None}
    q = deque([0])
    tree = set()
    while q:
        u = q.popleft()
        for s in S:
            v = tab[u][s]
            if v not in par:
                par[v] = u
                a, b = (u, v) if u < v else (v, u)
                tree.add(eid_map[(a, b)])
                q.append(v)
    cotree = [i for i in range(len(edges)) if i not in tree]
    dist_L = Counter()
    for _ in range(n_pruebas):
        vol = {eid: tuple(rng.randrange(mod) for _ in range(3)) for eid in cotree}

        def step(u, h, s):
            v = tab[u][s]
            a, b = (u, v) if u < v else (v, u)
            eid = eid_map[(a, b)]
            if eid not in vol:
                return v, h
            dv = vol[eid]
            if u < v:
                return v, tuple((x + y) % mod for x, y in zip(h, dv))
            return v, tuple((x - y) % mod for x, y in zip(h, dv))

        init = (0, (0, 0, 0))
        found = None
        for L in (4, 8, 16, 32):
            if L > max_L:
                break
            half = L // 2
            ends = defaultdict(list)
            ok = [False]
            lim = [0]
            max_dfs = 200000 if L <= 16 else 8000

            def dfs(st, d, vis):
                if ok[0]:
                    return
                if d == half:
                    lim[0] += 1
                    for prev in ends[st]:
                        if len(prev & vis) == 2:
                            ok[0] = True
                            return
                    if len(ends[st]) < 6:
                        ends[st].append(frozenset(vis))
                    return
                if lim[0] > max_dfs:
                    return
                u, h = st
                for s in S:
                    nst = step(u, h, s)
                    if nst not in vis:
                        vis.add(nst)
                        dfs(nst, d + 1, vis)
                        vis.remove(nst)
                        if ok[0]:
                            return

            dfs(init, 0, {init})
            if ok[0]:
                found = L
                break
        dist_L[found if found is not None else f">{max_L}"] += 1
    return dict(dist_L)


def analizar_Gamma5():
    print("\n=== ANALISIS DE GAMMA_5 (R5, orden 3750, metabeliano IT, minC = 32) ===")
    def step_gen(st, g):
        u, h = st
        if g == 'x':
            v = (u + 1) % 6
            dv = (1, 0, 0, 0) if u == 5 else (0, 0, 0, 0)
        elif g == 'X':
            v = (u - 1) % 6
            dv = (-1, 0, 0, 0) if u == 0 else (0, 0, 0, 0)
        else:
            v = (u + 3) % 6
            if u < 3:
                dv = (0, 1 if u == 0 else 0, 1 if u == 1 else 0, 1 if u == 2 else 0)
            else:
                dv = (0, -1 if v == 0 else 0, -1 if v == 1 else 0, -1 if v == 2 else 0)
        return (v, tuple((a + b) % 5 for a, b in zip(h, dv)))

    init = (0, (0, 0, 0, 0))
    w32 = 'x' * 24 + 't' + 'x' * 6 + 't'

    def run_word(start, w):
        st = start
        vs = []
        for c in w:
            vs.append(st)
            st = step_gen(st, c)
        assert st == start and len(set(vs)) == len(w)
        return set(vs)

    c1 = run_word(init, w32)
    # Buscar puente simple de largo 32 desde init saliendo por 'X' (única arista externa de init fuera de c1)
    # tal que en el extremo v exista un C32 (la misma palabra w32 desde v, o su espejo X^24 t X^6 t!) disjunto de c1 U B!
    rng = random.Random(2026)
    w32_variants = [
        'x' * 24 + 't' + 'x' * 6 + 't',
        'X' * 24 + 't' + 'X' * 6 + 't',
        'x' * 6 + 't' + 'x' * 24 + 't',
        'X' * 6 + 't' + 'X' * 24 + 't',
    ]
    handcuff_found = None
    for _ in range(300):
        # caminata simple aleatoria de largo 32 empezando en init -> X
        u = step_gen(init, 'X')
        if u in c1:
            continue
        vis = set(c1) | {u}
        path = ['X']
        ok = True
        for _step in range(31):
            cands = []
            for g in ('x', 'X', 't'):
                v = step_gen(u, g)
                if v not in vis:
                    cands.append((g, v))
            if not cands:
                ok = False
                break
            g, v = rng.choice(cands)
            path.append(g)
            vis.add(v)
            u = v
        if not ok:
            continue
        # Verificar si alguna variante de w32 desde u solo toca vis en {u}
        for wv in w32_variants:
            c2 = run_word(u, wv)
            if (c2 & vis) == {u}:
                handcuff_found = (''.join(path), wv)
                break
        if handcuff_found:
            break
    print("  Esposas (C32, B32, C32) en Gamma_5 (levanta a <= 256):", handcuff_found is not None)
    if handcuff_found:
        print(f"    Puente B32 = {handcuff_found[0]}, C2 = {handcuff_found[1]}")

    # Además: ¿tiene el cubrimiento abeliano universal de Gamma_5 un C64?
    # Basta una Theta(p, q, r) en Gamma_5 con p + q + r = 32!
    # En Gamma_5, el ciclo C12 más corto existe; busquemos directamente una Theta(p, q, r) con p+q+r = 32!
    # Primero encontrar un C12 desde init por BFS:
    dist = {init: 0}
    par = {init: None}
    q = deque([init])
    c12 = None
    while q and c12 is None:
        u = q.popleft()
        for g in ('x', 'X', 't'):
            v = step_gen(u, g)
            if v not in dist:
                dist[v] = dist[u] + 1
                par[v] = u
                q.append(v)
            elif par[u] != v and dist[u] + dist[v] + 1 == 12:
                # reconstruir ciclo
                p1, x = [], u
                while x is not None:
                    p1.append(x); x = par[x]
                p2, x = [], v
                while x is not None:
                    p2.append(x); x = par[x]
                # p1 y p2 terminan en init
                c12 = list(reversed(p1)) + p2[:-1]
                break
    # Si encontramos un camino simple de largo 20 desde c12[0] hasta algún c12[k] (k in 1..11)
    # internamente disjunto de c12, tenemos Theta(k, 12-k, 20) con p+q+r = 32 -> C64 en cubr. universal!
    c12_set = set(c12)
    theta32 = None
    # vecino externo de c12[0]
    ext0 = [step_gen(c12[0], g) for g in ('x', 'X', 't') if step_gen(c12[0], g) not in c12_set][0]
    for _ in range(2000):
        u = ext0
        vis = set(c12_set) | {u}
        for step_i in range(1, 20):
            if step_i == 19:
                # último paso debe llegar a c12[k] (k != 0)
                hits = [step_gen(u, g) for g in ('x', 'X', 't') if step_gen(u, g) in c12_set and step_gen(u, g) != c12[0]]
                if hits:
                    k = c12.index(hits[0])
                    theta32 = (k, 12 - k, 20)
                    break
            else:
                cands = [step_gen(u, g) for g in ('x', 'X', 't') if step_gen(u, g) not in vis]
                if not cands:
                    break
                u = rng.choice(cands)
                vis.add(u)
        if theta32:
            break
    print(f"  Theta(p,q,r) con p+q+r=32 en Gamma_5 (-> C64 en cubr. abeliano universal): {theta32}")


def main():
    rng = random.Random(2026)
    ruta = os.path.join(RAIZ, "data", "metabelian_2gen_100.jsonl")
    grupos_json = [json.loads(line) for line in open(ruta, encoding="utf-8")]

    u3_hits = 0
    still_open = []
    for rec in grupos_json:
        G = E.Grupo.desde_perms(rec["gens"], f"{rec['nombre']}({rec['orden']})")
        muestras = E.muestrear_conjuntos_cubicos(G, max_IT=4, max_III=4, rng=rng)
        for tipo, S in muestras:
            res = E.buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
            eq, uneq = res["best_equal"], res["best_unequal"]
            best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
            if best_b > 128:
                if contiene_U3(G, S):
                    u3_hits += 1
                else:
                    Q_cls = E.clasificar_cociente_cubico(G, S, tipo)
                    still_open.append((G.n, G.nombre, tipo, Q_cls, res["min_cyc"], G, S))

    print(f"=== PARTE 1 (393 grupos <= 100): Cobertura del Lema U3 sobre los 110 casos sin esposas <= 128 ===")
    print(f"  Cerrados INMEDIATAMENTE por Lema U3 (C4 o C16): {u3_hits} / {u3_hits + len(still_open)}")
    print(f"  Sobrevivientes SIN esposas <= 128 Y SIN U3:     {len(still_open)}")
    print(f"  Orden MAXIMO de los sobrevivientes:             {max((x[0] for x in still_open), default=0)}")
    by_key = Counter((x[0], x[1], x[2], x[3], x[4]) for x in still_open)
    for k, v in sorted(by_key.items()):
        # Si min_cyc == 4, mostrar estructura de C4
        ex = next(x for x in still_open if (x[0], x[1], x[2], x[3], x[4]) == k)
        extra = f" c4s_por_e={inspeccionar_componente_C4(ex[5], ex[6])}" if k[4] == 4 else ""
        print(f"    n={k[0]:<3} {k[1]:<22} {k[2]:<3} {k[3]:<14} minC={k[4]:<2} (x{v}){extra}")

    # Parte 2: Dih(B) 3-generados
    print("\n=== PARTE 2 (Dih(B) 3-gen): Cobertura de Lema U3 ===")
    u3_3g, open_3g = 0, []
    for mods in [(2, 4), (2, 6), (2, 8), (3, 3), (3, 6), (4, 4), (3, 9), (5, 5), (2, 10), (2, 12)]:
        G = E.Grupo.diedrico_gen(mods)
        for tipo, S in E.muestrear_conjuntos_cubicos(G, max_IT=0, max_III=8, rng=rng):
            res = E.buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
            eq, uneq = res["best_equal"], res["best_unequal"]
            best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
            if best_b > 128:
                if contiene_U3(G, S):
                    u3_3g += 1
                else:
                    open_3g.append((G.n, G.nombre, E.clasificar_cociente_cubico(G, S, tipo), res["min_cyc"], inspeccionar_componente_C4(G, S)))
    print(f"  Cerrados por Lema U3: {u3_3g}, Sobrevivientes: {len(open_3g)}")
    for k, v in sorted(Counter(open_3g).items()):
        print(f"    {k} -> {v}")

    # Parte 3: D_n (3 <= n <= 25) con min_cyc == 4
    print("\n=== PARTE 3 (D_n, 3 <= n <= 25): Cobertura de Lema U3 en minC == 4 ===")
    u3_dn, open_dn = Counter(), Counter()
    for n_d in range(3, 26):
        G = E.Grupo.diedrico_gen((n_d,), f"D_{n_d}")
        ternas = [(1, 2 * b + 1, 2 * c + 1)
                  for b in range(1, n_d) for c in range(b + 1, n_d)
                  if math.gcd(math.gcd(b, c), n_d) == 1]
        if n_d > 20:
            rng.shuffle(ternas)
            ternas = ternas[:40]
        for S in ternas:
            res = E.buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
            eq, uneq = res["best_equal"], res["best_unequal"]
            best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
            if best_b > 128:
                if contiene_U3(G, S):
                    u3_dn[(n_d, res["min_cyc"])] += 1
                else:
                    open_dn[(n_d, res["min_cyc"])] += 1
    print(f"  Cerrados por Lema U3: {dict(sorted(u3_dn.items()))}")
    print(f"  Sobrevivientes sin U3: {dict(sorted(open_dn.items()))}")

    # Parte 4: Cubrimientos abelianos aleatorios (frozenset corregido) en sobrevivientes representativos + D_19 R6
    print("\n=== PARTE 4: Cubrimientos abelianos aleatorios mod 5 en sobrevivientes (frozenset corregido) ===")
    seen_k = set()
    for n, nom, tipo, qcls, minc, G, S in sorted(still_open, key=lambda x: (x[0], x[1], x[2])):
        key = (nom, tipo, qcls, minc)
        if key in seen_k:
            continue
        seen_k.add(key)
        d = probar_cubrimientos(G, S, n_pruebas=15, mod=5, max_L=32, rng=rng)
        print(f"  n={n:<3} {nom:<22} {tipo:<3} {qcls:<14} minC={minc:<2} -> {d}")

    # Terna exacta R6 de D_19 (minC == 16)
    G19 = E.Grupo.diedrico_gen((19,), "D_19")
    S19_r6 = None
    for b in range(1, 19):
        for c in range(b + 1, 19):
            S = (1, 2 * b + 1, 2 * c + 1)
            r = E.buscar_esposas_cubico(G19, S, max_L_ciclo=16, max_bound=128)
            if r["min_cyc"] == 16:
                S19_r6 = (b, c, S, r)
                break
        if S19_r6:
            break
    if S19_r6:
        b, c, S, r = S19_r6
        d19 = probar_cubrimientos(G19, S, n_pruebas=15, mod=5, max_L=32, rng=rng)
        print(f"  D_19 R6 exacto {{s, r^{b}s, r^{c}s}} (n=38, minC=16, esposas={r['best_equal']}): {d19}")

    analizar_Gamma5()


if __name__ == "__main__":
    main()
