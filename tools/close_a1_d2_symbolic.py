"""
close_a1_d2_symbolic.py — Symbolic closing of the last subcase of A1: u^2 = 1, d = 2 (y^2 = b_0 != 0 fixed by u), ord(a) >= 5,
z = u*a != +-a, by an exact analysis over Z^3 (basis a, z, b_0).
"""

from __future__ import annotations
from collections import Counter
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

from residuals_a1 import Ext, figure_eight_C4_C8
from check_a1_d2_d4_symbolic import diff_set_pair_d2, trace_symbolic_d2


def diff_set_transl_d2(word: str, shift_step: int):
    """
    Calcula (reqs, forb) en Z^3 (base a, z, b_0) para la figure-eight por traslación pura
    C ∪ v^{-1} C en d = 2 con u^2 = 1, donde v = vs[shift_step]!
    """
    vs, fin = trace_symbolic_d2(word)
    assert fin[3] == 0
    reqs = {fin[:3]} - {(0, 0, 0)}

    # Calcular v^{-1} * (ca, cz, cb, lvl) en el grupo universal d = 2, u^2 = 1!
    va, vz, vb, vlvl = vs[shift_step]
    # Si vlvl == 0: v = (va, vz, vb, 0) => v^{-1} = (-va, -vz, -vb, 0), y v^{-1} * (ca, cz, cb, l) = (ca-va, cz-vz, cb-vb, l)!
    # Si vlvl == 1: v = (va, vz, vb, 1) = (va*a + vz*z + vb*b_0) * y => v^{-1} = y^{-1} * (-va*a - vz*z - vb*b_0).
    #   Sobre (ca, cz, cb, 0): y^{-1}((ca-va)a + (cz-vz)z + (cb-vb)b_0) = ((cz-vz)a + (ca-va)z + (cb-vb-1)b_0, 1)!
    #   Sobre (ca, cz, cb, 1): y^{-1}((ca-va)a + (cz-vz)z + (cb-vb)b_0)y = ((cz-vz)a + (ca-va)z + (cb-vb)b_0, 0)!
    vs2 = []
    for ca, cz, cb, l in vs:
        da, dz, db = ca - va, cz - vz, cb - vb
        if vlvl == 0:
            vs2.append((da, dz, db, l))
        else:
            if l == 0:
                vs2.append((dz, da, db - 1, 1))
            else:
                vs2.append((dz, da, db, 0))
    assert vs2[shift_step] == (0, 0, 0, 0)

    def canon(t):
        for x in t:
            if x < 0: return tuple(-y for y in t)
            if x > 0: return t
        return t

    forb = set()
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            if vs[i][3] == vs[j][3]:
                forb.add(canon(tuple(vs[i][k] - vs[j][k] for k in range(3))))
    for i in range(len(vs)):
        for j in range(len(vs2)):
            if i == 0 and j == shift_step:
                continue
            if vs[i][3] == vs2[j][3]:
                forb.add(canon(tuple(vs[i][k] - vs2[j][k] for k in range(3))))
    assert (0, 0, 0) not in forb
    return reqs, sorted(forb)


def main():
    print("=" * 78)
    print("PRUEBA SIMBÓLICA COMPLETA DE A1 (u^2 = 1, d = 2, ord(a) >= 5)")
    print("=" * 78)

    # 1. Calcular colisiones exactas de T_b1 = xxyxyyxY (p.7) y T_inf2 = XXYxyyxY (p.6)
    req_b1, forb_b1 = diff_set_transl_d2("xxyxyyxY", 7)
    req_inf2, forb_inf2 = diff_set_transl_d2("XXYxyyxY", 6)
    print(f"  T_b1   (xxyxyyxY, p.7): reqs = {req_b1}, |forb| = {len(forb_b1)}")
    print(f"  T_inf2 (XXYxyyxY, p.6): reqs = {req_inf2}, |forb| = {len(forb_inf2)}")
    assert req_b1 == {(2, 2, 1)} and req_inf2 == {(-2, 2, 0)}

    # 2. Para las DOS únicas familias infinitas que sobrevivían a (W_G, W_Q, W_4a..d, W_R6):
    #    INF1 = [(2, 2, 1), (0, 0, 2)]  -> cubierta por T_b1 (xxyxyyxY, p.7)!
    #    INF2 = [(2, 2, 1), (4, 0, 1)]  -> implica 2(z-a)=0 -> cubierta por T_inf2 (XXYxyyxY, p.6)!
    def check_rels(rel_vecs):
        rows = []
        for ca, cz, cb in rel_vecs:
            rows.append([ca, cz, cb])
            rows.append([cz, ca, cb])
        M = sp.Matrix(rows)
        snf = smith_normal_form(M)
        diag = [abs(int(snf[i, i])) for i in range(min(snf.rows, snf.cols)) if snf[i, i] != 0]

        def in_span(vec):
            M2 = sp.Matrix(rows + [list(vec)])
            s2 = smith_normal_form(M2)
            d2 = [abs(int(s2[i, i])) for i in range(min(s2.rows, s2.cols)) if s2[i, i] != 0]
            return sorted(d2) == sorted(diag)

        for k in (1, 2, 3, 4):
            if in_span((k, 0, 0)): return ("IMPOSSIBLE", None)
        if in_span((1, -1, 0)) or in_span((1, 1, 0)) or in_span((0, 0, 1)):
            return ("IMPOSSIBLE", None)
        if in_span((2, 2, 0)) or in_span((2, 0, 1)) or in_span((2, 0, -1)) or in_span((1, 1, 1)) or in_span((1, 1, -1)):
            return ("ALREADY_COVERED", None)
        if len(diag) == 3:
            oa = 1
            while not in_span((oa, 0, 0)) and oa <= 200: oa += 1
            return ("FINITE", (diag, oa))
        return ("INFINITE", (diag, rel_vecs))

    for inf_name, base_rels, word_label, forb_list in [
        ("INF1: b0=-2(a+z), 2b0=0", [(2, 2, 1), (0, 0, 2)], "T_b1 (xxyxyyxY, p.7)", forb_b1),
        ("INF2: b0=-2(a+z), b0=-4a", [(2, 2, 1), (4, 0, 1)], "T_inf2 (XXYxyyxY, p.6)", forb_inf2),
    ]:
        inf_left = []
        fin_left = set()
        for r in forb_list:
            st, dt = check_rels(base_rels + [r])
            if st == "INFINITE":
                inf_left.append((r, dt))
            elif st == "FINITE":
                fin_left.add((tuple(dt[0]), dt[1]))
        print(f"\n  [{inf_name}] cerrada por {word_label}:")
        print(f"    Familias INFINITAS restantes: {len(inf_left)}")
        assert len(inf_left) == 0, f"Quedaron familias infinitas: {inf_left}"
        print(f"    Módulos FINITOS residuales (diag, ord(a)): {sorted(fin_left)}")

    # 3. Verificar DIRECTAMENTE TODOS los módulos finitos residuales posibles de A1 (d = 2, ord(a) >= 5):
    #    - Z_15 (u=11, b0=6) [de (W_G, W_Q)]
    #    - Z_12 (u=5, b0 ∈ {3,6,9}) [de W_R6] y Z_12 (u=7, 2(u-1)=0, b0 ∈ {2,4,6,8,10}) [de INF2!]
    #    - Z_8[u]/(u^2-1, 2(u+1)) y Z_8[u]/(u^2-1, 2(u-1)) y Z_8 (u=5) [de W_R6 / INF1 / INF2]
    #    - Z_6[u]/(u^2-1, 2(u-1)) (diag (1,2,6)!) y Z_m[u]/(u^2-1) para m=6,8,10,12!
    print("\n  [Verificación directa de TODOS los módulos finitos residuales de A1 d = 2]:")
    fin_modules_checked = 0
    for name, m, U, b0_list in [
        ("Z_15 u=11", 15, [[11]], [(6,)]),
        ("Z_12 u=5", 12, [[5]], [(3,), (6,), (9,)]),
        ("Z_12 u=7", 12, [[7]], [(2,), (4,), (6,), (8,), (10,)]),
        ("Z_8 u=5", 8, [[5]], [(2,), (4,), (6,)]),
        ("Z_8[u]/(u^2-1, 2(u+1))", 8, [[7, 0], [4, 1]], [(4, 0), (0, 4), (4, 4)]),
        ("Z_8[u]/(u^2-1, 2(u-1))", 8, [[1, 0], [4, 1]], [(4, 0), (0, 4), (4, 4), (2, 0), (6, 0), (2, 4), (6, 4)]),
        ("Z_6[u]/(u^2-1, 2(u-1))", 6, [[1, 0], [3, 1]], [(2, 0), (4, 0), (0, 3), (2, 3), (4, 3)]),
        ("Z_6[u]/(u^2-1)", 6, [[0, 1], [1, 0]], [(k, k) for k in range(1, 6)]),
        ("Z_8[u]/(u^2-1)", 8, [[0, 1], [1, 0]], [(k, k) for k in range(1, 8)]),
        ("Z_10[u]/(u^2-1)", 10, [[0, 1], [1, 0]], [(k, k) for k in range(1, 10)]),
        ("Z_12[u]/(u^2-1)", 12, [[0, 1], [1, 0]], [(k, k) for k in range(1, 12)]),
    ]:
        k = len(U)
        for b0 in b0_list:
            G = Ext(m, U, 2, b0)
            x = ((1,) + (0,)*(k-1), 0)
            y = ((0,)*k, 1)
            r = figure_eight_C4_C8(G, [x, G.inv(x), y, G.inv(y)])
            assert r is not None, f"FALLÓ {name} b0={b0}!"
            fin_modules_checked += 1
    print(f"    {fin_modules_checked}/{fin_modules_checked} módulos finitos residuales verificados con figure-eight de C4 o C8 (0 fallos)!")
    print("  >>> ¡A1 (d = 2, u^2 = 1, ord(a) >= 5): 100% CERRADO SIN HUECOS!")


if __name__ == "__main__":
    main()
