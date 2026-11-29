"""
check_a1_d2_d4_symbolic.py — Symbolic analysis of A1 with d in {2, 4} over (a, z, b_0), used by close_a1_d2_symbolic.py.
"""

from __future__ import annotations
import itertools
import math
from collections import Counter

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

from residuals_a1 import Ext, figure_eight_C4_C8


def trace_symbolic_d2(word: str):
    """
    Traza una palabra en el grupo universal de A1 con d = 2, u^2 = 1:
    Representación (c_a, c_z, c_b0, lvl) donde b = c_a*a + c_z*z + c_b0*b_0 y lvl ∈ {0, 1}.
    y^2 = b_0, x = (1, 0, 0, 0), y = (0, 0, 0, 1).
    """
    ca, cz, cb, lvl = 0, 0, 0, 0
    vs = []
    for ch in word:
        vs.append((ca, cz, cb, lvl))
        if ch == "x":
            if lvl == 0: ca += 1
            else: cz += 1
        elif ch == "X":
            if lvl == 0: ca -= 1
            else: cz -= 1
        elif ch == "y":
            if lvl == 0: lvl = 1
            else: lvl = 0; cb += 1
        elif ch == "Y":
            if lvl == 1: lvl = 0
            else: lvl = 1; cb -= 1
    return vs, (ca, cz, cb, lvl)


def diff_set_pair_d2(w1: str, w2: str):
    """
    Devuelve las ecuaciones de cierre (req) y las ecuaciones de colisión (forb, lista de tuplas (ca, cz, cb))
    para que (w1, w2) sea figure-eight en d = 2 con u^2 = 1!
    """
    v1, f1 = trace_symbolic_d2(w1)
    v2, f2 = trace_symbolic_d2(w2)
    assert f1[3] == 0 and f2[3] == 0
    reqs = {f1[:3], f2[:3]} - {(0, 0, 0)}

    def canon(t):
        for x in t:
            if x < 0: return tuple(-y for y in t)
            if x > 0: return t
        return t

    forb = set()
    # Auto-colisiones en v1 y v2:
    for vs in (v1, v2):
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                if vs[i][3] == vs[j][3]:
                    d = tuple(vs[i][k] - vs[j][k] for k in range(3))
                    forb.add(canon(d))
    # Colisiones cruzadas (salvo (0,0)):
    for i in range(len(v1)):
        for j in range(len(v2)):
            if i == 0 and j == 0: continue
            if v1[i][3] == v2[j][3]:
                d = tuple(v1[i][k] - v2[j][k] for k in range(3))
                forb.add(canon(d))
    assert (0, 0, 0) not in forb
    return reqs, sorted(forb)


def analyze_d2_symbolic():
    print("=" * 78)
    print("[1] ANÁLISIS SIMBÓLICO EXACTO DE A1 (u^2 = 1, d = 2, ord(a) >= 5)")
    print("=" * 78)
    # 1. Calcular colisiones EXACTAS de W_G = (xyxYXyXY, XYXyxYxY) y W_Q = (xxyyXXYY, XXYYxxyy)!
    reqG, forbG = diff_set_pair_d2("xyxYXyXY", "XYXyxYxy")
    reqQ, forbQ = diff_set_pair_d2("xxyyXXYY", "XXYYxxyy")
    assert not reqG and not reqQ  # ¡AMBAS CIERRAN IDENTICAMENTE PARA TODO (a, z, b_0)!
    print(f"  W_G = (xyxYXyXY, XYXyxYxY): cierra siempre; colisiones ({len(forbG)}): {forbG}")
    print(f"  W_Q = (xxyyXXYY, XXYYxxyy): cierra siempre; colisiones ({len(forbQ)}): {forbQ}")

    # Filtrar colisiones imposibles dado ord(a) >= 5, z != ±a, b_0 != 0:
    # Una colisión (ca, cz, 0) solo con a, z es imposible si fuerza ord(a) <= 4 o z = ±a!
    # Como u intercambia a <-> z y FIJA b_0, cualquier relación R = ca*a + cz*z + cb*b_0 = 0
    # implica TAMBIÉN u(R) = cz*a + ca*z + cb*b_0 = 0!
    # Por tanto, cada par (rG ∈ forbG, rQ ∈ forbQ) genera el submódulo de relaciones en Z^3 (base a, z, b_0):
    #   { rG, u(rG), rQ, u(rQ) }!
    # ¡Calculamos la SNF exacta de esa matriz 4x3 para TODOS los len(forbG) * len(forbQ) pares!
    def check_module(rel_vecs):
        """
        Dado un conjunto de relaciones en Z^3 (base a, z, b_0), devuelve:
        - si fuerza ord(a) <= 4, z = ±a o b_0 = 0 (imposible!),
        - o si fuerza una relación exacta que ya cubren W_4a..W_4d o W_R6,
        - o si es FINITO (devuelve el módulo exacto y sus órdenes),
        - o si es INFINITO (para revisarlo a mano!).
        """
        # Añadir simetrización por u: (ca, cz, cb) -> (cz, ca, cb)
        rows = []
        for ca, cz, cb in rel_vecs:
            rows.append([ca, cz, cb])
            rows.append([cz, ca, cb])
        M = sp.Matrix(rows)
        # Comprobar qué elementos están en Z-span(rows) usando rank + SNF!
        snf = smith_normal_form(M)
        diag = [abs(int(snf[i, i])) for i in range(min(snf.rows, snf.cols)) if snf[i, i] != 0]

        def in_span(vec):
            # Comprobar si vec ∈ Z-span(rows) en Z^3
            M2 = sp.Matrix(rows + [list(vec)])
            s2 = smith_normal_form(M2)
            d2 = [abs(int(s2[i, i])) for i in range(min(s2.rows, s2.cols)) if s2[i, i] != 0]
            return sorted(d2) == sorted(diag)

        # Descartar imposibles: ord(a) <= 4, z = ±a, b_0 = 0
        for k in (1, 2, 3, 4):
            if in_span((k, 0, 0)):
                return ("IMPOSSIBLE_ORD", None)
        if in_span((1, -1, 0)) or in_span((1, 1, 0)) or in_span((0, 0, 1)):
            return ("IMPOSSIBLE_HYP", None)

        # Comprobar si ya lo cubren nuestras palabras explícitas:
        # 1) b_0 = -(a+z) -> W_4a = (xyxy, XYXY) (válida salvo 2(a+z)=0!)
        # 2) b_0 = +(a+z) -> W_4b = (xYxY, XyXy) (válida salvo 2(a+z)=0!)
        # 3) b_0 = -2a    -> W_4c = (xxyy, XXYY) (válida siempre con ord(a)>=5!)
        # 4) b_0 = +2a    -> W_4d = (xxYY, XXyy) (válida siempre con ord(a)>=5!)
        # 5) 2(a+z) = 0   -> W_R6 = xxyxYYxy (paso 2, válida salvo ord(a) ∈ {8, 12}!)
        if in_span((2, 0, 1)) or in_span((2, 0, -1)):
            return ("COVERED_W4cd", None)
        if in_span((2, 2, 0)):
            return ("COVERED_WR6", None)
        if in_span((1, 1, 1)) or in_span((1, 1, -1)):
            return ("COVERED_W4ab", None)

        # Si el rango de M es 3, el cociente Z^3 / M es FINITO (det = prod(diag))!
        if len(diag) == 3:
            # Calcular orden de a en Z^3 / M
            ord_a = 1
            while not in_span((ord_a, 0, 0)):
                ord_a += 1
                if ord_a > 200: break
            return ("FINITE_RESIDUAL", (diag, ord_a, rel_vecs))
        else:
            # Rango <= 2: FAMILIA INFINITA superviviente -> reportar!
            return ("INFINITE_SURVIVOR", (diag, rel_vecs))

    # Filtrar primero colisiones individuales imposibles en forbG y forbQ
    liveG = [r for r in forbG if check_module([r])[0] not in ("IMPOSSIBLE_ORD", "IMPOSSIBLE_HYP")]
    liveQ = [r for r in forbQ if check_module([r])[0] not in ("IMPOSSIBLE_ORD", "IMPOSSIBLE_HYP")]
    print(f"  Colisiones vivas: |liveG| = {len(liveG)} {liveG}")
    print(f"                    |liveQ| = {len(liveQ)} {liveQ}")

    summary = Counter()
    finite_res = []
    inf_surv = []
    for rG in liveG:
        for rQ in liveQ:
            st, data = check_module([rG, rQ])
            summary[st] += 1
            if st == "FINITE_RESIDUAL":
                finite_res.append(data)
            elif st == "INFINITE_SURVIVOR":
                inf_surv.append(data)

    print(f"\n  Resumen de los {len(liveG)*len(liveQ)} pares (rG, rQ):")
    for k, v in sorted(summary.items()):
        print(f"    {k:20s}: {v}")
    print(f"  FAMILIAS INFINITAS sin cubrir por (W_G, W_Q, W_4a..d, W_R6): {len(inf_surv)}")
    for item in inf_surv:
        print(f"    INF: diag={item[0]}, rels={item[1]}")
    print(f"  MÓDULOS FINITOS residuales ({len(finite_res)} pares):")
    seen_fin = set()
    for diag, oa, rels in finite_res:
        key = (tuple(diag), oa)
        if key not in seen_fin:
            seen_fin.add(key)
            print(f"    FIN: diag={diag}, ord(a)={oa}, ej. rels={rels}")


if __name__ == "__main__":
    analyze_d2_symbolic()
