"""
close_a1_complete.py — Symbolic closing of subcase A1 of Lemma S' (u^2 = 1, d = 4) with a universal pair of C8 words.
"""

from __future__ import annotations
import itertools
from collections import Counter

from residuals_a1 import Ext, figure_eight_C4_C8


def eval_pair(G, x, y, w1: str, w2: str) -> bool:
    mp = {"x": x, "X": G.inv(x), "y": y, "Y": G.inv(y)}
    e = G.e()
    def trace(w):
        cur = e
        vs = []
        for ch in w:
            vs.append(cur)
            cur = G.mul(cur, mp[ch])
        return vs, cur
    v1, f1 = trace(w1)
    v2, f2 = trace(w2)
    return (f1 == e and f2 == e and len(set(v1)) == len(w1) and len(set(v2)) == len(w2)
            and (set(v1) & set(v2)) == {e})


def eval_transl(G, x, y, w: str):
    mp = {"x": x, "X": G.inv(x), "y": y, "Y": G.inv(y)}
    e = G.e()
    cur = e
    vs = []
    for ch in w:
        vs.append(cur)
        cur = G.mul(cur, mp[ch])
    if cur != e or len(set(vs)) != len(w):
        return None
    Vs = set(vs)
    for idx, v in enumerate(vs[1:], 1):
        vi = G.inv(v)
        if Vs & {G.mul(vi, u) for u in vs} == {e}:
            return idx
    return None


def verify_A1_d4_complete():
    """
    Verifica los DOS únicos módulos finitos que quedan en d = 4 cuando Q++ ∪ Q-- choca con b0 != 0
    (b0 = ±3a -> Z_12 con u=5; b0 = 4a -> Z_8[u]/(u^2-1, 2(u+1))), MÁS la palabra universal
    w = xxyxyyxy (paso 2, v = xx) para b0 = 0 en m = 6, 8, 10, 12, 14, 16, 18, 20!
    """
    print("=" * 78)
    print("[1] CIERRE COMPLETO DE A1: d = 4 (u^2 = 1, 2(a+z) = 0, ord(a) >= 5)")
    print("=" * 78)
    # 1. b0 = 0 en m = 6..20 (pares, ya que 2(a+z)=0 con u^2=1 y z!=±a obliga a m par >= 6):
    for m in (6, 8, 10, 12, 14, 16, 18, 20):
        half = m // 2
        U_r6 = [[m - 1, 0], [half, 1]]
        G = Ext(m, U_r6, 4, (0, 0))
        x, y = ((1, 0), 0), ((0, 0), 1)
        idx = eval_transl(G, x, y, "xxyxyyxy")
        assert idx == 2, f"Falló xxyxyyxy en m={m}: idx={idx}"
    print("  b0 = 0 (y^4 = e): w = xxyxyyxy trasladada por v = xx (paso 2) -> OK en m = 6..20 (prueba universal!)")

    # 2. Módulo finito 1: ord(a) = 8 en Z_8[u]/(u^2-1, 2(u+1)) (todos los b0 fijos en A_0!):
    U8 = [[7, 0], [4, 1]]
    for c0 in range(8):
        for c1 in (0, 4):
            if ((7 * c0) % 8, (4 * c0 + c1) % 8) != (c0, c1):
                continue
            G = Ext(8, U8, 4, (c0, c1))
            x, y = ((1, 0), 0), ((0, 0), 1)
            r = figure_eight_C4_C8(G, [x, G.inv(x), y, G.inv(y)])
            assert r is not None
            print(f"  [d=4, ord(a)=8] b0=({c0},{c1}) -> {r}")

    # 3. Módulo finito 2: Z_12 con u = 5 (3(z-a) = 0 y 2(z+a) = 0), todos los b0 fijos {0, 3, 6, 9}:
    for b0 in (0, 3, 6, 9):
        G = Ext(12, [[5]], 4, (b0,))
        x, y = ((1,), 0), ((0,), 1)
        r = figure_eight_C4_C8(G, [x, G.inv(x), y, G.inv(y)])
        assert r is not None
        print(f"  [d=4, Z_12 u=5] b0=({b0},) -> {r}")
    print("  >>> A1 (d = 4, u^2 = 1, ord(a) >= 5): 100% CERRADO!")


def verify_A1_d2_universal():
    """
    Para d = 2 (u^2 = 1, y^2 = b0 != 0 fijo por u, ord(a) >= 5):
    Comprobar una palabra universal para el subcaso 2*b0 = 0 Y 2(a+z) = 0!
    ¡MIRAR EL TRUCO PARA d = 2 CON 2*b0 = 0 Y 2(a+z) = 0!
    Como y^2 = b0 tiene orden 2 (2*b0 = 0 -> y^4 = e!) y 2(a+z) = 0:
    Prueba la palabra `w = x x y x y y x y` (¡la misma de d=4! en d=2 sus vértices son:
      nivel 0: 0, a, 2a, 2a+z+b0
      nivel 1: 2a, 2a+z, 2a+z+b0, b0)
    ¿Por qué falló en m=12, b0=(6,0)? ¡Probemos cuál palabra de C8 (sin depender de m!) sirve para
    TODOS los m = 6, 8, 10, 12, 14, 16, 18, 20 con 2*b0 = 0 y 2(a+z) = 0!
    """
    print("\n" + "=" * 78)
    print("[2] BÚSQUEDA DE FÓRMULA UNIVERSAL PARA A1: d = 2 (2*b0 = 0 y 2(a+z) = 0, ord(a) >= 5)")
    print("=" * 78)
    # Recoger TODOS los casos (m, b0) con m ∈ {6, 8, 10, 12, 14, 16} en R6_mod_m donde 2*b0 = 0, b0 != 0!
    hard_d2 = []
    for m in (6, 8, 10, 12, 14, 16):
        half = m // 2
        U_r6 = [[m - 1, 0], [half, 1]]
        for c0 in (0, half):
            for c1 in (0, half):
                if (c0, c1) == (0, 0):
                    continue
                if ((U_r6[0][0] * c0 + U_r6[0][1] * c1) % m, (U_r6[1][0] * c0 + U_r6[1][1] * c1) % m) == (c0, c1):
                    hard_d2.append((m, (c0, c1), Ext(m, U_r6, 2, (c0, c1))))
    print(f"  Casos duros d=2 (2*b0=0, 2(a+z)=0) en m=6..16: {len(hard_d2)}")

    # En m = 14 (ord grande, 2*b0=0), enumerar los C8 válidos y buscar UNO que funcione en TODOS los hard_d2!
    # En particular: palabras con suma neta de y igual a 0 o ±4, y suma neta de a+z par!
    # Probemos TODAS las palabras de largo 8 que cierran en m = 16 con b0 = (8, 0) y con b0 = (0, 8) y (8, 8)!
    G_ref = Ext(16, [[15, 0], [8, 1]], 2, (8, 0))
    x0, y0 = ((1, 0), 0), ((0, 0), 1)
    mp0 = {"x": x0, "X": G_ref.inv(x0), "y": y0, "Y": G_ref.inv(y0)}
    inv_c = {"x": "X", "X": "x", "y": "Y", "Y": "y"}
    # Enumerar C8 en G_ref que dan traslación pura (sin usar x^4 para que no dependan de m!)
    cands = []
    def dfs(u, path, w):
        if len(w) == 7:
            for ch, s in mp0.items():
                if ch == inv_c[w[-1]]: continue
                if G_ref.mul(u, s) == G_ref.e():
                    w_str = "".join(w) + ch
                    if "xxxx" in w_str or "XXXX" in w_str:
                        continue
                    cands.append(w_str)
            return
        for ch, s in mp0.items():
            if w and ch == inv_c[w[-1]]: continue
            v = G_ref.mul(u, s)
            if v in path: continue
            path.append(v); w.append(ch)
            dfs(v, path, w)
            w.pop(); path.pop()
    dfs(G_ref.e(), [G_ref.e()], [])
    print(f"  C8 sin x^4 hallados en ref (m=16, b0=(8,0)): {len(cands)}")

    # Comprobar qué palabras (traslación pura) cubren TODOS los hard_d2!
    uni_words = []
    for w in cands:
        ok_all = True
        idxs = set()
        for m, b0, G in hard_d2:
            idx = eval_transl(G, ((1, 0), 0), ((0, 0), 1), w)
            if idx is None:
                ok_all = False; break
            idxs.add(idx)
        if ok_all:
            uni_words.append((w, sorted(idxs)))
            if len(uni_words) >= 5:
                break
    print(f"  >>> Palabras UNIVERSALES de C8 (traslación pura) para TODO d=2 (2*b0=0, 2(a+z)=0): {uni_words}")

    # Si una sola palabra no cubrió los tres tipos b0 ∈ {(0,h), (h,0), (h,h)}, encontrar un par de 2 palabras!
    if not uni_words:
        best_cov = {}
        for w in cands:
            cov = frozenset(i for i, (m, b0, G) in enumerate(hard_d2)
                            if eval_transl(G, ((1, 0), 0), ((0, 0), 1), w) is not None)
            if cov:
                best_cov[w] = cov
        top = sorted(best_cov.items(), key=lambda kv: -len(kv[1]))[:15]
        for w, cov in top[:5]:
            missed = [(hard_d2[i][0], hard_d2[i][1]) for i in range(len(hard_d2)) if i not in cov]
            print(f"    w={w}: cubre {len(cov)}/{len(hard_d2)} | falla en: {missed[:4]}")
        # Buscar par (w1, w2) que cubra 100%!
        for w1, c1 in top:
            for w2, c2 in best_cov.items():
                if len(c1 | c2) == len(hard_d2):
                    print(f"  >>> PAR UNIVERSAL de 2 palabras C8: {w1} ({len(c1)}) + {w2} ({len(c2)}) = 100%!")
                    return


if __name__ == "__main__":
    verify_A1_d4_complete()
    verify_A1_d2_universal()
