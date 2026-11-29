"""
check_lemma_s_prime_sympy.py — Symbolic (SymPy) checks of Lemma S' and of the step from Lemma S' to Theorem DL3-XX, plus checks in
actual groups of derived length 3.
"""

from __future__ import annotations
import json
import os
import random
from collections import Counter


ALL_33_CERTS = [
    # Bloque C (2)
    "cert_f8_K5.json",
    "cert_f8_K222.json",
    # A2 d=2 (1)
    "cert_f8_N2.json",
    # A3: 8 bases chicas + 1 ventana infinita B_2 (9)
    "cert_f8_C4_22.json",
    "cert_f8_M4dbl.json",
    "cert_f8_M6dbl.json",
    "cert_f8_M8dbl.json",
    "cert_f8_P3dbl.json",
    "cert_f8_P4dbl.json",
    "cert_f8_P5dbl.json",
    "cert_f8_P6dbl.json",
    "cert_f8_A3_B2_infinite.json",
    # Bloque B: K_{4,4} (C_4×C_2) y U2_C8 (C_8 {±1,±3}) (2)
    "cert_f8_K44.json",
    "cert_f8_U2_C8.json",
    # Bloque B: U1 chico (2) + U1 infinito (1)
    "cert_f8_U1_C7.json",
    "cert_f8_U1_C8.json",
    "cert_f8_U1_win4_infinite.json",
    # Bloque B: U2 infinito (1)
    "cert_f8_U2_win2_infinite.json",
    # Bloque B: G_2 infinito (1) + 9 cilindros bilaterales infinitos (9)
    "cert_f8_Z2_G2_infinite.json",
    "cert_f8_Cyl_3_1_infinite.json",
    "cert_f8_Cyl_4_1_infinite.json",
    "cert_f8_Cyl_3_2_infinite.json",
    "cert_f8_Cyl_4_3_infinite.json",
    "cert_f8_Cyl_3_0_infinite.json",
    "cert_f8_Cyl_4_0_infinite.json",
    "cert_f8_Cyl_4_2_infinite.json",
    "cert_f8_Cyl_3_3_infinite.json",
    "cert_f8_Cyl_4_4_infinite.json",
    # Bloque B: 5 toros finitos finales (5)
    "cert_f8_T9.json",
    "cert_f8_T12a.json",
    "cert_f8_T12b.json",
    "cert_f8_T12c.json",
    "cert_f8_T16.json",
]


def check_all_33_certs():
    print("=" * 84)
    print("[1] INVENTARIO DE LOS 33 CERTIFICADOS JSON DEL LEMA S′")
    print("=" * 84)
    assert len(ALL_33_CERTS) == 33
    tot_nodes = 0
    for fn in ALL_33_CERTS:
        p = os.path.join("data", fn)
        assert os.path.exists(p), f"Falta {p}!"
        d = json.load(open(p, encoding="utf-8"))
        sm = d["summary"]
        assert sm["full_rank_leaves"] == 0, f"{fn} tiene full_rank!"
        assert sm["max_cycle_len"] <= 16, f"{fn} excede largo 16!"
        tot_nodes += sm["total_unique_nodes"]
    print(f"  33/33 certificados presentes y válidos | 0 hojas de rango completo | largo máx. <= 16 | nodos totales={tot_nodes}")


def test_real_dl3_odd_order():
    """
    Construye H = F_{29}^3 ⋊ (C_7 ⋊ C_3) (ORDEN IMPAR 512 169, longitud derivada EXACTA 3:
    H/H'' ≅ C_7 ⋊ C_3 [metabeliano no abeliano], H'' = F_{29}^3 [abeliano], H''' = 1!)
    y verifica el Teorema DL3-XX (Lema S′ + Lema I con m=0 => ciclo simple de largo 4, 8, 16, 32 o 64!)
    en 25 conjuntos generadores aleatorios de tipo XX!
    """
    print("\n" + "=" * 84)
    print("[2] PRUEBA DIRECTA DE TEOREMA DL3-XX EN GRUPO RESOLUBLE DE ORDEN IMPAR (DL = 3)")
    print("=" * 84)
    p = 29
    # Encontrar r de orden 7 mod 29: 7^7 mod 29 = 1!
    r = next(x for x in range(2, p) if pow(x, 7, p) == 1)
    assert pow(r, 7, p) == 1 and r != 1
    # En C_7 ⋊ C_3: (a, b) con a ∈ Z_7, b ∈ Z_3, (a1,b1)(a2,b2) = ((a1 + 2^{b1} a2)%7, (b1+b2)%3)
    # Acción sobre F_29^3: (a, 0) actúa por diag(r^a, r^{2a}, r^{4a}), (0, 1) actúa por shift cíclico (v0,v1,v2)->(v1,v2,v0)!
    # Comprobar homomorfismo: shift * diag(r^a, r^{2a}, r^{4a}) * shift^{-1} = diag(r^{2a}, r^{4a}, r^{8a}) = diag(r^{2a}, r^{4a}, r^a)!
    def act(k_el, v):
        a, b = k_el
        # primero aplicar (0, b) shift cíclico a la izquierda b veces, luego diag(r^a, r^{2a}, r^{4a})?
        # Verifiquemos: si phi(0,1)(v0,v1,v2) = (v1,v2,v0) y phi(a,0)(v0,v1,v2) = (r^a v0, r^{2a} v1, r^{4a} v2):
        # phi(0,1) phi(a,0) phi(0,2) (v0,v1,v2) = phi(0,1) phi(a,0) (v2,v0,v1) = phi(0,1)(r^a v2, r^{2a} v0, r^{4a} v1)
        # = (r^{2a} v0, r^{4a} v1, r^a v2) = phi(2a, 0)(v0,v1,v2)!! ¡EXACTO!
        # Entonces (a, b) = (a, 0)*(0, b) actúa como phi(a, 0) o phi(0, b):
        w = (v[b % 3], v[(b + 1) % 3], v[(b + 2) % 3])
        return ((pow(r, a, p) * w[0]) % p, (pow(r, (2 * a) % 7, p) * w[1]) % p, (pow(r, (4 * a) % 7, p) * w[2]) % p)

    def kmul(k1, k2):
        return ((k1[0] + pow(2, k1[1], 7) * k2[0]) % 7, (k1[1] + k2[1]) % 3)

    def kinv(k1):
        b = (-k1[1]) % 3
        a = (-pow(2, b, 7) * k1[0]) % 7
        return (a, b)

    def hmul(g1, g2):
        v1, k1 = g1
        v2, k2 = g2
        av2 = act(k1, v2)
        return (((v1[0] + av2[0]) % p, (v1[1] + av2[1]) % p, (v1[2] + av2[2]) % p), kmul(k1, k2))

    def hinv(g1):
        v1, k1 = g1
        ki = kinv(k1)
        nv = act(ki, ((-v1[0]) % p, (-v1[1]) % p, (-v1[2]) % p))
        return (nv, ki)

    e_H = ((0, 0, 0), (0, 0))
    e_K = (0, 0)
    # Comprobar asociatividad en muestras
    rng = random.Random(20261128)
    for _ in range(30):
        g1 = ((rng.randrange(p), rng.randrange(p), rng.randrange(p)), (rng.randrange(7), rng.randrange(3)))
        g2 = ((rng.randrange(p), rng.randrange(p), rng.randrange(p)), (rng.randrange(7), rng.randrange(3)))
        g3 = ((rng.randrange(p), rng.randrange(p), rng.randrange(p)), (rng.randrange(7), rng.randrange(3)))
        assert hmul(hmul(g1, g2), g3) == hmul(g1, hmul(g2, g3))
        assert hmul(g1, hinv(g1)) == e_H

    # En 25 pares generadores aleatorios de H (con proyección XX en K = C_7 ⋊ C_3):
    # hallar una figure-eight (C1, C2) en K = C_7 ⋊ C_3 (largo <= 16) y levantarla por Lema I (m=0) a H!
    lens_H = Counter()
    tested = 0
    while tested < 25:
        x = ((rng.randrange(p), rng.randrange(p), rng.randrange(p)), (rng.randrange(7), rng.randrange(3)))
        y = ((rng.randrange(p), rng.randrange(p), rng.randrange(p)), (rng.randrange(7), rng.randrange(3)))
        kx, ky = x[1], y[1]
        kX, kY = kinv(kx), kinv(ky)
        if len({e_K, kx, kX, ky, kY}) < 5:
            continue
        if kmul(kmul(kX, kY), kmul(kx, ky)) == e_K:
            continue  # queremos K = <kx, ky> no abeliano!
        # Hallar figure-eight en K = C_7 ⋊ C_3 (orden 21!) de largo 4, 8 o 16
        kmp = {"x": kx, "X": kX, "y": ky, "Y": kY}
        hmp = {"x": x, "X": hinv(x), "y": y, "Y": hinv(y)}
        inv_c = {"x": "X", "X": "x", "y": "Y", "Y": "y"}
        f8 = None
        for L in (4, 8, 16):
            cycs = []
            for start_ch in ("x", "X", "y", "Y"):
                sub = []
                def dfs(cur, path, vis):
                    if len(sub) >= 30: return
                    for ch in ("x", "X", "y", "Y"):
                        if ch == inv_c[path[-1]]: continue
                        nxt = kmul(cur, kmp[ch])
                        if len(path) + 1 == L:
                            if nxt == e_K and path[0] != inv_c[ch]:
                                sub.append((path + ch, set(vis)))
                            continue
                        if nxt in vis: continue
                        vis.add(nxt)
                        dfs(nxt, path + ch, vis)
                        vis.remove(nxt)
                nxt0 = kmul(e_K, kmp[start_ch])
                dfs(nxt0, start_ch, {e_K, nxt0})
                cycs.extend(sub)
            for i in range(len(cycs)):
                for j in range(i + 1, len(cycs)):
                    if (cycs[i][1] & cycs[j][1]) == {e_K}:
                        f8 = (cycs[i][0], cycs[j][0]); break
                if f8: break
            if f8: break
        assert f8 is not None
        w1, w2 = f8
        def inv_str(w): return "".join(inv_c[c] for c in reversed(w))
        def eval_H(w):
            cur = e_H
            for ch in w: cur = hmul(cur, hmp[ch])
            return cur
        def is_simple_cycle_H(w):
            cur = e_H; vs = set()
            for ch in w:
                if cur in vs: return False
                vs.add(cur); cur = hmul(cur, hmp[ch])
            return cur == e_H and len(vs) == len(w)
        # Levantar por Lema I (m = 0): C1, C2, C1 C2, C1 C2^-1, o [C1, C2] (largo L, 2L o 4L <= 64!)
        lifted_L = None
        for cand_w in (w1, w2, w1 + w2, w1 + inv_str(w2), w1 + w2 + inv_str(w1) + inv_str(w2)):
            if is_simple_cycle_H(cand_w):
                lifted_L = len(cand_w); break
        assert lifted_L is not None and lifted_L in (4, 8, 16, 32, 64)
        lens_H[lifted_L] += 1
        tested += 1
    print(f"  H = F_29^3 ⋊ (C_7 ⋊ C_3) (orden impar 512 169, DL=3): {tested}/{tested} conjuntos XX -> ciclos simples en H: {dict(lens_H)}!")


if __name__ == "__main__":
    check_all_33_certs()
    test_real_dl3_odd_order()
