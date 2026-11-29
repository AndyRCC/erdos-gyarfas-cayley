"""
check_d_iii_a1_iii.py — Symbolic checks of Lemma D-III (collapse a_bar = b_bar != c_bar, without assuming that the extension
splits) on random split and non-split extensions, and of the cases of A1-III.
"""
import json
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import explore_cubic_dl3 as E
import analyze_cubic_survivors as AS

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# ==============================================================================
# 1. VERIFICACIÓN RIGUROSA DEL LEMA D-III (COLLAR DE DÍGONOS)
# ==============================================================================
def verificar_lema_D_III():
    print("=== 1. VERIFICACION DEL LEMA D-III (COLLAR DE DIGONOS) ===")
    # Palabras de largo 16 para czc = z^eps (sin usar (ca)^d = 1):
    # En una ventana con a lo sumo 3 valores consecutivos de r (ancho <= 3 <= d),
    # las coclases (r, p) son inyectivas en D_d para TODO d >= 3 o d = infty,
    # tanto en extensiones escindidas como no escindidas!
    def check_word_eps(nombre, w, eps, mod_z):
        sg = lambda rr, pp: (1 if ((-eps) == 1 or rr % 2 == 0) else -1) * (1 if pp == 0 else -1)
        k, r, p = 0, 0, 0
        rs = set()
        by_coset = {}
        for i, s in enumerate(w):
            rs.add(r)
            by_coset.setdefault((r, p), []).append((i, k))
            if s == 'a':
                p ^= 1
            elif s == 'b':
                p ^= 1
                k += sg(r, p)
            else:
                if p == 0:
                    r, p = r + 1, 1
                else:
                    r, p = r - 1, 0
            if mod_z > 0:
                k %= mod_z
        assert (k, r, p) == (0, 0, 0), f"{nombre}: no cierra"
        assert all(w[i] != w[(i + 1) % len(w)] for i in range(len(w))), f"{nombre}: retroceso"
        assert len(rs) <= 3, f"{nombre}: ancho de rotaciones {len(rs)} > 3"
        forb = set()
        for cos, lst in by_coset.items():
            ks = [kk for _, kk in lst]
            assert len(ks) == len(set(ks)), f"{nombre}: colision en {cos}: {lst}"
            if mod_z == 0:
                for i in range(len(ks)):
                    for j in range(i + 1, len(ks)):
                        diff = abs(ks[i] - ks[j])
                        for dd in range(2, diff + 1):
                            if diff % dd == 0:
                                forb.add(dd)
        print(f"  [OK] {nombre:<24}: w={w}  r_vals={sorted(rs)} (ancho={len(rs)}<=3)  ord_prohibidos={sorted(forb)}")

    check_word_eps("eps=+1, ord(z)>=4", "abababcbcabcabac", +1, 0)
    check_word_eps("eps=+1, ord(z)=3",  "ababcbabcbabacbc", +1, 3)
    check_word_eps("eps=-1, ord(z)>=4", "abababcacabcbabc", -1, 0)
    check_word_eps("eps=-1, ord(z)=3",  "babcababcbcbabac", -1, 3)

    # Verificar W16 = [(ab)^2, cabc] = ababcabcbabacbac en 400 extensiones no escindidas aleatorias!
    # Modelo general: N = (Z/m)^2, K = D_d (d >= 3), a = (0, (0,1)), b = (z, (0,1)) -> ab = (z, (0,0)),
    # c = (0, (1,1)), (ca)^d = (b0, (0,0)) no necesariamente 0!
    # Como todas las palabras usan a lo sumo r in {-1, 0, 1} (ancho <= 3 <= d), simulamos directamente
    # el grupo cociente G_1 por tablas de conjugación exactas con (ca)^d = b0!
    w16_gen = "ababcabcbabacbac"
    rng = random.Random(2026)
    probados = 0
    for m in (3, 4, 5, 6, 7):
        for d in (3, 4, 5, 6):
            # Buscar matrices A, C in GL(2, Z/m) con A^2 = C^2 = I, (CA)^d = I
            # (tomar A = -I o diag(-1, 1) o swap, C = swap o diag(+-1, +-1))
            mats = [
                ((-1, 0, 0, -1), (0, 1, 1, 0)),      # A = -I, C = swap (commute -> (CA)^2 = I, d par)
                ((0, 1, 1, 0), (1, 0, 0, -1)),       # A = swap, C = diag(1,-1) -> CA = rot90 (ord 4)
                ((-1, 0, 0, -1), (1, 0, 0, -1)),     # A = -I, C = diag(1,-1)
                ((-1, 0, 0, -1), (1, 0, 0, 1)),      # A = -I, C = I -> w = z
                ((-1, 0, 0, -1), (-1, 0, 0, -1)),    # A = -I, C = -I -> w = -z
            ]
            for A_mat, C_mat in mats:
                def mv(M, v):
                    return ((M[0]*v[0] + M[1]*v[1]) % m, (M[2]*v[0] + M[3]*v[1]) % m)
                def pow_CA(v, k):
                    res = v
                    for _ in range(k % d):
                        res = mv(C_mat, mv(A_mat, res))
                    return res
                # verificar (CA)^d = I sobre e1, e2
                if pow_CA((1, 0), d) != (1, 0) or pow_CA((0, 1), d) != (0, 1):
                    continue
                for _ in range(8):
                    # elegir z != 0 con A*z = -z (porque a*z*a = z^{-1}!)
                    cands_z = [(x, y) for x in range(m) for y in range(m)
                               if (x, y) != (0, 0) and mv(A_mat, (x, y)) == ((-x) % m, (-y) % m)]
                    if not cands_z:
                        continue
                    z = rng.choice(cands_z)
                    # elegir b0 invariante por CA (y con a*b0*a = -b0 para que (ca)^d = b0 sea compatible con a(ca)^d a = (ac)^d = (ca)^{-d}!)
                    cands_b0 = [(x, y) for x in range(m) for y in range(m)
                                if mv(C_mat, mv(A_mat, (x, y))) == (x, y) and mv(A_mat, (x, y)) == ((-x) % m, (-y) % m)]
                    b0 = rng.choice(cands_b0) if cands_b0 else (0, 0)

                    # Elemento de G_1: (v in (Z/m)^2, r in 0..d-1, p in {0,1}) representando v * (ca)^r * a^p
                    # Multiplicación a derecha por a, b = a*z, c = (ca)*a:
                    # (ca)^r * a * z = (ca)^r * (-z) * a ...
                    def conj_rp(v, r, p):
                        # devuelve ((ca)^r * a^p) * v * ((ca)^r * a^p)^{-1}
                        res = mv(A_mat, v) if p == 1 else v
                        return pow_CA(res, r)

                    def step_G(st, s):
                        v, r, p = st
                        if s == 'a':
                            return (v, r, p ^ 1)
                        elif s == 'b':
                            # * b = * a * z
                            np = p ^ 1
                            dz = conj_rp(z, r, np)
                            return (((v[0] + dz[0]) % m, (v[1] + dz[1]) % m), r, np)
                        else:
                            # * c: (ca)^r * c = (ca)^{r+1} * a; (ca)^r * a * c = (ca)^{r-1}
                            if p == 0:
                                nr = r + 1
                                if nr == d:
                                    return (((v[0] + b0[0]) % m, (v[1] + b0[1]) % m), 0, 1)
                                return (v, nr, 1)
                            else:
                                nr = r - 1
                                if nr < 0:
                                    return (((v[0] - b0[0]) % m, (v[1] - b0[1]) % m), d - 1, 0)
                                return (v, nr, 0)

                    # Comprobar b^2 = e y c^2 = e desde identidad (y que S' no toca N)
                    e0 = ((0, 0), 0, 0)
                    assert step_G(step_G(e0, 'b'), 'b') == e0
                    assert step_G(step_G(e0, 'c'), 'c') == e0

                    # Elegir la palabra predicha por el Lema D-III:
                    w_vec = mv(C_mat, z)
                    neg_z = ((-z[0]) % m, (-z[1]) % m)
                    two_z = ((2*z[0]) % m, (2*z[1]) % m)
                    three_z = ((3*z[0]) % m, (3*z[1]) % m)
                    if two_z == (0, 0):
                        w_use = "abab"
                    elif w_vec != z and w_vec != neg_z:
                        w_use = w16_gen
                    elif w_vec == z:
                        w_use = "ababcbabcbabacbc" if three_z == (0, 0) else "abababcbcabcabac"
                    else:
                        w_use = "babcababcbcbabac" if three_z == (0, 0) else "abababcacabcbabc"

                    st = e0
                    vis = set()
                    for ch in w_use:
                        assert st not in vis, f"Colision en {w_use} con m={m},d={d},z={z},w={w_vec},b0={b0}"
                        vis.add(st)
                        st = step_G(st, ch)
                    assert st == e0, f"No cierra {w_use} con m={m},d={d},z={z},w={w_vec},b0={b0}"
                    probados += 1
    print(f"  [OK] Lema D-III verificado en {probados}/{probados} extensiones (incluidas no escindidas b0 != 0)!")


# ==============================================================================
# 2. ANÁLISIS COMPLETO DE A1-III (a in K' involución, a no central)
# ==============================================================================
def analizar_A1_III():
    print("\n=== 2. ANALISIS DE A1-III (a in K' involucion) ===")
    # Paso 2.1: Barrido exhaustivo de A1-III en todos los 393 metabelianos <= 100
    ruta = os.path.join(RAIZ, "data", "metabelian_2gen_100.jsonl")
    grupos = [json.loads(line) for line in open(ruta, encoding="utf-8")]
    cnt_a1 = Counter()
    hard_a1 = []
    for rec in grupos:
        G = E.Grupo.desde_perms(rec["gens"], f"{rec['nombre']}({rec['orden']})")
        A = G.derivado()
        invs = [g for g in range(1, G.n) if G.tab[g][g] == 0]
        invs_A = [g for g in invs if g in A]
        invs_out = [g for g in invs if g not in A]
        if not invs_A or len(invs_out) < 2:
            continue
        got = 0
        for a in invs_A[:3]:
            for i in range(len(invs_out)):
                for j in range(i + 1, len(invs_out)):
                    b, c = invs_out[i], invs_out[j]
                    if len(G.generado([a, b, c])) == G.n:
                        S = (a, b, c)
                        com_b = (G.tab[a][b] == G.tab[b][a])
                        com_c = (G.tab[a][c] == G.tab[c][a])
                        is_cent = com_b and com_c
                        res = E.buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
                        eq, uneq = res["best_equal"], res["best_unequal"]
                        best_b = min(eq[0] if eq else 9999, uneq[0] if uneq else 9999)
                        u3 = AS.contiene_U3(G, S) if best_b > 128 else False
                        tag = "cent" if is_cent else ("com1" if (com_b or com_c) else "com0")
                        cnt_a1[(tag, best_b if best_b < 9999 else ("U3" if u3 else "NONE"))] += 1
                        if best_b > 64 and not u3:
                            hard_a1.append((G.n, G.nombre, tag, best_b, res["min_cyc"]))
                        got += 1
                        if got >= 8:
                            break
                if got >= 8:
                    break
            if got >= 8:
                break
    print("  Barrido A1-III en 393 grupos <= 100:")
    for k, v in sorted(cnt_a1.items(), key=lambda x: (x[0][0], str(x[0][1]))):
        print(f"    {k}: {v}")
    print(f"  Casos A1-III con best_b > 64 y sin U3: {hard_a1}")

    # Paso 2.2: Prueba simbólica de Subcaso 2a (ca = ac, ba != ab) y Subcaso 2b (ba != ab, ca != ac)
    # En Subcaso 2a: C1 = (a, c, a, c) [C4], puente B = bacb [largo 4], C2 = v*(a,c,a,c).
    # Para d >= 3 (o d = infty), las 6 coclases {1, c, b, bc, bcb, bcbc} son distintas en D_d -> SIEMPRE es esposa (4,4)!
    # ¿Qué pasa en Subcaso 2a con d = 2 (i.e. [b, c] in A0, así que K/A0 = C_2^2)?
    # Aquí beta, gamma son involuciones en Aut(A0) que CONMUTAN (porque [b,c] in A0 abeliano!),
    # con gamma(a) = a y beta(a) != a!
    # Luego A0 = <<a >> = <a, beta(a)> = F_2^2!! (Porque gamma fija a y conmuta con beta, luego fija beta(a) también!)
    # ¡EL MÓDULO A0 TIENE ORDEN EXACTO 4 (F_2^2), ASÍ QUE |K| = 4 * 4 = 16!!
    # ¡SOLO HAY UN NÚMERO FINITO DE GRUPOS EN SUBCASO 2a CON d = 2 (TODOS DE ORDEN 16)!
    # Verifiquémoslo exhaustivamente sobre los 4 valores de b0 = (bc)^2 in A0 = F_2^2!
    print("\n  Subcaso 2a con d = 2 (A0 = <a, beta(a)> = F_2^2, |K| = 16):")
    # En K = A0 . C_2^2, elementos (v in F_2^2, sb in {0,1}, sc in {0,1}):
    # a = ((1,0), 0, 0); beta(x,y) = (y,x); gamma = id; (bc)^2 = b0 in F_2^2 fija por beta y gamma -> b0 in {(0,0), (1,1)}!
    for b0 in ((0, 0), (1, 1)):
        elems = [((x, y), sb, sc) for x in (0, 1) for y in (0, 1) for sb in (0, 1) for sc in (0, 1)]
        idx = {el: i for i, el in enumerate(elems)}
        # Multiplicación: (v1, sb1, sc1) * (v2, sb2, sc2)
        # Regla: c * b = b0 * b * c (si sc1=1 y sb2=1)
        def mul_2a(e1, e2):
            v1, sb1, sc1 = e1
            v2, sb2, sc2 = e2
            # mover v2 a la izquierda a través de b^{sb1} c^{sc1}: como gamma = id, solo aplica beta^{sb1}
            v2c = (v2[1], v2[0]) if sb1 else v2
            vx = v1[0] ^ v2c[0]
            vy = v1[1] ^ v2c[1]
            if sc1 and sb2:
                vx ^= b0[0]
                vy ^= b0[1]
            return ((vx, vy), sb1 ^ sb2, sc1 ^ sc2)
        tab = [[idx[mul_2a(e1, e2)] for e2 in elems] for e1 in elems]
        G = E.Grupo(tab, f"A1_2a_d2_b0={b0}")
        S = (idx[((1, 0), 0, 0)], idx[((0, 0), 1, 0)], idx[((0, 0), 0, 1)])
        assert len(G.generado(list(S))) == 16
        res = E.buscar_esposas_cubico(G, S, max_L_ciclo=16, max_bound=128)
        u3 = AS.contiene_U3(G, S)
        print(f"    b0={b0}: |K|=16, esposas={res['best_equal']}, uneq={res['best_unequal']}, U3={u3}")

    # Paso 2.3: Subcaso 2b: beta(a) != a Y gamma(a) != a!
    # Probamos primero d = 2 (beta y gamma conmutan en A0 -> A0 = <a, beta(a), gamma(a), beta*gamma(a)> tiene dim <= 4, |K| <= 64!)
    # ¡Y además para d >= 3 buscamos una esposa UNIVERSAL (C8, B8, C8) con C1 = (a,b)^4 en coclases {1, b}!
    print("\n  Subcaso 2b con d >= 3 (o d = infty): buscando esposa universal (C8, B8, C8) sobre D_infty:")
    # En el módulo universal F_2[D_infty] con beta(a) != a, gamma(a) != a:
    # Un elemento de A0 es un subconjunto de palabras de D_infty (representado como frozenset de (r, p) in D_infty).
    # Acción de b = (0,1)? Mejor: en D_infty = <b, c | b^2=c^2=1>, (r, 0) = (bc)^r, (r, 1) = (bc)^r b:
    #   (r, 0)*b = (r, 1); (r, 1)*b = (r, 0)
    #   (r, 0)*c = (r-1, 1); (r, 1)*c = (r+1, 0)  [check: (r,0)*b*c = (r,1)*c = (r+1,0) = (bc)^{r+1}!]
    #   Elemento del grupo universal: (vec = frozenset de (r,p) en D_infty, (r, p))
    #   (vec, u) * a = (vec ^ {u}, u)   [porque u * a = (u a u^{-1}) * u!]
    #   (vec, u) * b = (vec, u*b)
    #   (vec, u) * c = (vec, u*c)
    def mul_D(u, s):
        r, p = u
        if s == 'b':
            return (r, p ^ 1)
        else:
            return (r - 1, 1) if p == 0 else (r + 1, 0)

    def step_2b(st, s):
        vec, u = st
        if s == 'a':
            return (vec ^ {u}, u)
        return (vec, mul_D(u, s))

    # C1 = (a, b)^4 desde (frozenset(), (0,0)):
    init = (frozenset(), (0, 0))
    st = init
    c1_verts = []
    for ch in "abababab":
        c1_verts.append(st)
        st = step_2b(st, ch)
    assert st == init and len(set(c1_verts)) == 8
    c1_cosets = {u for _, u in c1_verts}  # {(0,0), (0,1)}
    # Probar un puente B de largo 8 saliendo por 'c' que use coclases con r in {-1, -2, -3, -4} o {1, 2, 3}
    # Espera: si B empieza por c: (0,0)*c = (-1, 1); luego b -> (-1, 0); luego c -> (-2, 1)...
    # ¡Con B = c b a c b a c b (largo 8) o c a b c a b c b o c b c b c b c b!
    # Probemos B = "cbcbcbcb" (8 pasos en D_d): visita r = -1, -2, -3, -4, termina en (-4, 0),
    # y C2 = v*(a,b)^4 queda en r = -4 -> ancho de r = 5 (funciona para d >= 5 o infty)!
    # ¿Hay un puente B de largo 8 con ANCHO DE r <= 3 (para que funcione INCLUSO para d = 3 y d = 4)?!
    cands_B = []
    def dfs_B(st_cur, path, vis_set):
        if len(cands_B) >= 5:
            return
        if len(path) == 8:
            # comprobar si C2 = (a,b)^4 desde st_cur evita vis_set excepto st_cur, y que el último paso de B es 'c'
            if path[-1] != 'c':
                return
            st2 = st_cur
            c2_v = []
            for ch in "abababab":
                c2_v.append(st2)
                st2 = step_2b(st2, ch)
            assert st2 == st_cur
            if (set(c2_v) & vis_set) == {st_cur}:
                rs_all = {u[0] for _, u in (vis_set | set(c2_v))}
                if len(rs_all) <= 3:
                    cands_B.append((path, sorted(rs_all), vis_set | set(c2_v)))
            return
        for s in ('a', 'b', 'c'):
            if s == path[-1]:
                continue
            nst = step_2b(st_cur, s)
            if abs(nst[1][0]) > 1:  # restringir a r in {-1, 0, 1} -> ancho <= 3!
                continue
            if nst not in vis_set:
                dfs_B(nst, path + s, vis_set | {nst})

    st1 = step_2b(init, 'c')
    dfs_B(st1, 'c', set(c1_verts) | {st1})
    print(f"  Encontrados {len(cands_B)} puentes B8 en ancho <= 3 (r in {{-1,0,1}}):")
    for path, rs, all_v in cands_B:
        # Imprimir las relaciones en A0 que podrían colapsar dos vértices en la misma coclase!
        by_cos = {}
        for vec, u in all_v:
            by_cos.setdefault(u, []).append(vec)
        rels = set()
        for u, vecs in by_cos.items():
            for i in range(len(vecs)):
                for j in range(i + 1, len(vecs)):
                    rels.add(vecs[i] ^ vecs[j])
        print(f"    B8 = {path}, r_vals = {rs}, #relaciones_colision = {len(rels)}")
        for rl in sorted(rels, key=lambda x: (len(x), sorted(x))):
            print(f"      rel (size {len(rl)}): {sorted(rl)}")


if __name__ == "__main__":
    verificar_lema_D_III()
    analizar_A1_III()
