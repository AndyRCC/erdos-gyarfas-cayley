"""
verify_two_level_sympy_it.py — Independent exact verifier (SymPy hermite_normal_form) of the 19 two-level certificates of DL3-IT,
including A4 and the ladder window W_lad(9).
"""
import glob
import json
import os
import sys
import time
from collections import deque
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATOS = os.path.join(RAIZ, "data")
ALPH = ('x', 'X', 't')
INV = {'x': 'X', 'X': 'x', 't': 't'}


class LatSymPy:
    def __init__(self, rows, beta):
        self.beta = beta
        nz = [list(map(int, r)) for r in rows if any(x != 0 for x in r)]
        if not nz:
            self.key = ()
            self.rank = 0
            self.piv_rows = ()
            return
        H = hermite_normal_form(sp.Matrix(nz).T)
        cols = [tuple(int(H[i, j]) for i in range(beta)) for j in range(H.cols)]
        self.key = tuple(cols)
        self.rank = len(cols)
        mat = [list(c) for c in cols]
        r_idx = 0
        piv_rows = []
        for col in range(beta):
            while True:
                nz_i = [i for i in range(r_idx, len(mat)) if mat[i][col] != 0]
                if not nz_i:
                    break
                p = min(nz_i, key=lambda i: abs(mat[i][col]))
                if p != r_idx:
                    mat[r_idx], mat[p] = mat[p], mat[r_idx]
                if mat[r_idx][col] < 0:
                    mat[r_idx] = [-x for x in mat[r_idx]]
                if len(nz_i) == 1:
                    break
                pv = mat[r_idx][col]
                for i in range(r_idx + 1, len(mat)):
                    if mat[i][col] != 0:
                        q = mat[i][col] // pv
                        for j in range(col, beta):
                            mat[i][j] -= q * mat[r_idx][j]
            if r_idx < len(mat) and mat[r_idx][col] != 0:
                pv = mat[r_idx][col]
                for i in range(r_idx):
                    q = mat[i][col] // pv
                    if q != 0:
                        for j in range(col, beta):
                            mat[i][j] -= q * mat[r_idx][j]
                piv_rows.append((col, pv, tuple(mat[r_idx])))
                r_idx += 1
        assert r_idx == self.rank
        self.piv_rows = tuple(piv_rows)

    def contains(self, v):
        w = list(v)
        for col, pv, row in self.piv_rows:
            if w[col] == 0:
                continue
            if w[col] % pv != 0:
                return False
            q = w[col] // pv
            for j in range(col, self.beta):
                w[j] -= q * row[j]
        return all(x == 0 for x in w)

    def reduce(self, v):
        w = list(v)
        for col, pv, row in self.piv_rows:
            q = w[col] // pv
            if q != 0:
                for j in range(col, self.beta):
                    w[j] -= q * row[j]
        return tuple(w)


def apply_mv(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def inv_close_sympy(lat, vecs, mats, full_group=False):
    beta = lat.beta
    if full_group:
        extra = []
        for v in vecs:
            for M in mats:
                img = apply_mv(M, v)
                if not lat.contains(img):
                    extra.append(img)
        return LatSymPy(list(lat.key) + extra, beta) if extra else lat
    cur = LatSymPy(list(lat.key) + list(vecs), beta) if vecs else lat
    while True:
        extra = []
        for row in cur.key:
            for M in mats:
                img = apply_mv(M, row)
                if not cur.contains(img):
                    extra.append(img)
        if not extra:
            return cur
        cur = LatSymPy(list(cur.key) + extra, beta)


def verificar_nivel2_IT(trans, cert2):
    n = cert2["n_verts"]
    beta = cert2["beta"]
    assert len(trans) == n and beta == n // 2 + 1
    tree = [(int(u), s) for u, s in cert2["tree_edges"]]
    cotree = [(int(u), s) for u, s in cert2["cotree_edges"]]
    assert len(tree) == n - 1 and len(cotree) == beta

    # Verificar grafo simple 3-regular IT (x/X inversas, t involución, 3 vecinos distintos)
    for u in range(n):
        vx, vX, vt = trans[u]['x'], trans[u]['X'], trans[u]['t']
        assert vx != u and vX != u and vt != u
        assert trans[vt]['t'] == u and trans[vx]['X'] == u and trans[vX]['x'] == u
        assert len({vx, vX, vt}) == 3

    edge_vec = {}
    for u, s in tree:
        v = trans[u][s]
        edge_vec[(u, s)] = (0,) * beta
        edge_vec[(v, INV[s])] = (0,) * beta
    for i, (u, s) in enumerate(cotree):
        v = trans[u][s]
        vec = tuple(1 if k == i else 0 for k in range(beta))
        edge_vec[(u, s)] = vec
        edge_vec[(v, INV[s])] = tuple(-x for x in vec)
    assert len(edge_vec) == 3 * n

    tadj = {u: [] for u in range(n)}
    for u, s in tree:
        v = trans[u][s]
        tadj[u].append((v, s))
        tadj[v].append((u, INV[s]))
    tpath = {0: []}
    q = deque([0])
    while q:
        u = q.popleft()
        for v, s in tadj[u]:
            if v not in tpath:
                tpath[v] = tpath[u] + [(u, s, v)]
                q.append(v)
    assert len(tpath) == n

    def fund_cyc(i):
        u, s = cotree[i]
        v = trans[u][s]
        return tpath[u] + [(u, s, v)] + [(b, INV[l], a) for a, l, b in reversed(tpath[v])]

    gen_mats = []
    for g in cert2["gen_imgs0"]:
        mp = {0: g}
        qq = deque([0])
        while qq:
            u = qq.popleft()
            for s in ALPH:
                v = trans[u][s]
                w = trans[mp[u]][s]
                if v not in mp:
                    mp[v] = w
                    qq.append(v)
                else:
                    assert mp[v] == w, "No preserva etiquetas!"
        assert len(mp) == n
        cols = []
        for i in range(beta):
            vec = [0] * beta
            for au, lbl, _ in fund_cyc(i):
                ev = edge_vec[(mp[au], lbl)]
                for k in range(beta):
                    vec[k] += ev[k]
            cols.append(tuple(vec))
        gen_mats.append(tuple(tuple(cols[j][i] for j in range(beta)) for i in range(beta)))

    nodes_map = {}
    for nd in cert2["nodes"]:
        lat = LatSymPy(nd["hnf"], beta)
        assert inv_close_sympy(lat, [], gen_mats).key == lat.key, "Nodo Nivel 2 no K-invariante!"
        nodes_map[lat.key] = (lat, nd)
    assert () in nodes_map, "Falta raíz M = 0 en Nivel 2!"

    max_L = 0
    for key, (lat, nd) in nodes_map.items():
        w = nd["walk"]
        L = len(w)
        assert L in (4, 8, 16, 32, 64), f"Largo inválido {L}"
        max_L = max(max_L, L)
        assert all(w[i] != INV[w[(i + 1) % L]] for i in range(L)), "Retroceso en caminata Nivel 2!"
        u = 0
        v = (0,) * beta
        verts = [(0, v)]
        for ch in w:
            ev = edge_vec[(u, ch)]
            v = tuple(v[k] + ev[k] for k in range(beta))
            u = trans[u][ch]
            verts.append((u, v))
        assert u == 0 and lat.contains(v), "Caminata Nivel 2 no cierra mod M!"
        seen_diff = set()
        for i in range(L):
            for j in range(i + 1, L):
                if verts[i][0] == verts[j][0]:
                    diff = tuple(verts[j][1][k] - verts[i][1][k] for k in range(beta))
                    assert not lat.contains(diff), "Colisión dentro de M en Nivel 2!"
                    if diff not in seen_diff:
                        seen_diff.add(diff)
                        ch = inv_close_sympy(lat, [diff], gen_mats)
                        assert ch.key in nodes_map, f"Falta hijo en Nivel 2! rk={ch.rank}"
    return len(nodes_map), max_L


def verificar_ventana_IT(cert, ruta_json, t0):
    k = cert["k_squares"]
    assert cert["n_cols"] == k + 1
    e0 = tuple(1 if i == 0 else 0 for i in range(k))

    def shifts(v):
        nz = [i for i, x in enumerate(v) if x != 0]
        if not nz:
            return []
        lo, hi = nz[0], nz[-1]
        w = hi - lo + 1
        out = []
        for st in range(k - w + 1):
            row = [0] * k
            for idx in range(w):
                row[st + idx] = v[lo + idx]
            out.append(tuple(row))
        return out

    def shift_close_single_pass(lat, diff):
        """Clausura canónica single-pass M' = M + <shifts(diff)> (100% independiente de base)."""
        return LatSymPy(list(lat.key) + shifts(diff), k)

    def step_w(u, vec, ch):
        j, s = u // 2, u % 2
        if ch == 't':
            return 2 * j + (1 - s), vec
        elif ch == 'x':
            assert j < k, f"Paso 'x' fuera de ventana en col {j}!"
            if s == 0:
                return 2 * (j + 1), vec
            nv = list(vec); nv[j] += 1
            return 2 * (j + 1) + 1, tuple(nv)
        elif ch == 'X':
            assert j > 0, f"Paso 'X' fuera de ventana en col {j}!"
            if s == 0:
                return 2 * (j - 1), vec
            nv = list(vec); nv[j - 1] -= 1
            return 2 * (j - 1) + 1, tuple(nv)
        raise AssertionError(f"Letra desconocida {ch}")

    nodes_map = {}
    for nd in cert["nodes"]:
        lat = LatSymPy(nd["hnf"], k)
        assert not lat.contains(e0), "Nodo ventana ya podado (abeliano)!"
        nodes_map[lat.key] = (lat, nd)
    assert () in nodes_map, "Falta raíz () en ventana!"

    max_b = 0
    for key, (lat, nd) in nodes_map.items():
        assert nd["kind"] == "handcuff"
        u0 = int(nd["u0"])
        assert 0 <= u0 < 2 * (k + 1)
        w1, B, w2 = nd["w1"], nd["B"], nd["w2"]
        L1, L2, b = len(w1), len(w2), len(B)
        s_tot = L1 + L2 + 2 * b
        assert L1 in (4, 8, 16, 32) and L2 in (4, 8, 16, 32) and b >= 1
        assert (s_tot & (s_tot - 1) == 0) and 2 * s_tot <= 256
        max_b = max(max_b, 2 * s_tot)
        assert all(w1[i] != INV[w1[(i + 1) % L1]] for i in range(L1))
        assert all(w2[i] != INV[w2[(i + 1) % L2]] for i in range(L2))
        assert all(B[i] != INV[B[i + 1]] for i in range(b - 1))
        assert B[0] != w1[0] and B[0] != INV[w1[-1]]
        assert w2[0] != INV[B[-1]] and w2[-1] != B[-1]

        u, vec = u0, (0,) * k
        v1 = []
        for ch in w1:
            v1.append((u, vec)); u, vec = step_w(u, vec, ch)
        assert u == u0 and lat.contains(vec), "w1 no cierra mod M en ventana!"
        u, vec = u0, (0,) * k
        vB = []
        for ch in B:
            u, vec = step_w(u, vec, ch); vB.append((u, vec))
        ue, ve = u, vec
        v2 = []
        for ch in w2:
            v2.append((u, vec)); u, vec = step_w(u, vec, ch)
        assert u == ue and lat.contains(tuple(vec[i] - ve[i] for i in range(k))), "w2 no cierra mod M en ventana!"

        all_v = v1 + vB + v2[1:]
        seen_diff = set()
        for i in range(len(all_v)):
            for j in range(i + 1, len(all_v)):
                if all_v[i][0] == all_v[j][0]:
                    diff = tuple(all_v[i][1][idx] - all_v[j][1][idx] for idx in range(k))
                    assert not lat.contains(diff), "Colisión dentro de M en ventana!"
                    if diff not in seen_diff:
                        seen_diff.add(diff)
                        ch = shift_close_single_pass(lat, diff)
                        assert ch.key != lat.key
                        if not ch.contains(e0):
                            assert ch.key in nodes_map, f"Falta hijo no podado en ventana W_lad({k})!"

    print(f"[SYMPY OK] {os.path.basename(ruta_json):<36}: VENTANA W_lad({k}) {len(nodes_map)} nodos, 0 fallos, cota<={max_b} ({time.time()-t0:.2f}s)", flush=True)


def verificar_cert_IT_archivo(ruta_json):
    t0 = time.time()
    cert = json.load(open(ruta_json, encoding="utf-8"))
    schema = cert["schema"]
    if schema == "dl3_IT_level2_single_v1":
        trans = {int(u): d for u, d in cert["trans"].items()}
        nn, mL = verificar_nivel2_IT(trans, cert)
        print(f"[SYMPY OK] {os.path.basename(ruta_json):<36}: Nivel 2 {nn} nodos, max_ciclo<={mL} ({time.time()-t0:.2f}s)", flush=True)
        return
    if schema == "dl3_IT_window_v1":
        verificar_ventana_IT(cert, ruta_json, t0)
        return

    assert schema == "dl3_IT_two_level_v1", f"Schema inesperado: {schema}"
    binfo = cert["base"]
    n_base = binfo["n_verts"]
    beta = binfo["beta"]
    trans = {int(u): d for u, d in binfo["trans"].items()}
    assert len(trans) == n_base and beta == n_base // 2 + 1

    # Reconstruir edge_vec, action_mats, F_simple y comm_vecs DESDE CERO a partir de trans + tree/cotree!
    tree = [(int(u), s) for u, s in binfo["tree_edges"]]
    cotree = [(int(u), s) for u, s in binfo["cotree_edges"]]
    assert len(tree) == n_base - 1 and len(cotree) == beta
    edge_vec = {}
    for u, s in tree:
        v = trans[u][s]
        edge_vec[(u, s)] = (0,) * beta
        edge_vec[(v, INV[s])] = (0,) * beta
    for i, (u, s) in enumerate(cotree):
        v = trans[u][s]
        vec = tuple(1 if k == i else 0 for k in range(beta))
        edge_vec[(u, s)] = vec
        edge_vec[(v, INV[s])] = tuple(-x for x in vec)
    assert len(edge_vec) == 3 * n_base

    # Reconstruir Q (automorfismos por traslación) y sus matrices en H_1(Y; Z)
    tadj = {u: [] for u in range(n_base)}
    for u, s in tree:
        v = trans[u][s]
        tadj[u].append((v, s)); tadj[v].append((u, INV[s]))
    tpath = {0: []}; qq = deque([0])
    while qq:
        u = qq.popleft()
        for v, s in tadj[u]:
            if v not in tpath:
                tpath[v] = tpath[u] + [(u, s, v)]; qq.append(v)
    assert len(tpath) == n_base

    def fund_cyc(i):
        u, s = cotree[i]; v = trans[u][s]
        return tpath[u] + [(u, s, v)] + [(b, INV[l], a) for a, l, b in reversed(tpath[v])]

    # Generar Q desde transiciones 'x' y 't' (como Q es abeliano, g -> trans[g][s] son traslaciones izquierdas!)
    perms_Q = [tuple(range(n_base))]
    seen_p = {perms_Q[0]}
    gen_p = [tuple(trans[u][s] for u in range(n_base)) for s in ('x', 't')]
    qi = 0
    while qi < len(perms_Q):
        p = perms_Q[qi]; qi += 1
        for gp in gen_p:
            np = tuple(gp[p[u]] for u in range(n_base))
            if np not in seen_p:
                seen_p.add(np); perms_Q.append(np)
    assert len(perms_Q) == n_base

    mats = []
    seen_m = set()
    for perm in perms_Q:
        for u in range(n_base):
            for s in ALPH:
                assert perm[trans[u][s]] == trans[perm[u]][s], "No es automorfismo de Q!"
        cols = []
        for i in range(beta):
            vec = [0] * beta
            for au, lbl, _ in fund_cyc(i):
                ev = edge_vec[(perm[au], lbl)]
                for k in range(beta):
                    vec[k] += ev[k]
            cols.append(tuple(vec))
        mat = tuple(tuple(cols[j][i] for j in range(beta)) for i in range(beta))
        if mat not in seen_m:
            seen_m.add(mat); mats.append(mat)

    # Reconstruir F_simple y comm_vecs desde cero
    F_set = set()
    for u in range(n_base):
        for i1, s1 in enumerate(ALPH):
            for s2 in ALPH[i1 + 1:]:
                if trans[u][s1] == trans[u][s2]:
                    v = trans[u][s1]
                    vec = tuple(edge_vec[(u, s1)][k] + edge_vec[(v, INV[s2])][k] for k in range(beta))
                    if any(vec):
                        for M_q in mats:
                            F_set.add(apply_mv(M_q, vec))
    F_simple = list(F_set)

    # Conmutador [x, t] = x t X t desde 0
    u_c = 0; v_c = [0] * beta
    for ch in "xtXt":
        ev = edge_vec[(u_c, ch)]
        for k in range(beta): v_c[k] += ev[k]
        u_c = trans[u_c][ch]
    assert u_c == 0 and any(v_c)
    comm_vec = tuple(v_c)

    def is_pruned(lat):
        if any(lat.contains(fv) for fv in F_simple):
            return True
        if lat.contains(comm_vec):
            return True
        return False

    def step_v(u, vec, s):
        ev = edge_vec[(u, s)]
        return trans[u][s], tuple(vec[i] + ev[i] for i in range(beta))

    def check_handcuff(lat, w1, B, w2):
        L1, L2, b = len(w1), len(w2), len(B)
        s_tot = L1 + L2 + 2 * b
        assert L1 in (4, 8, 16, 32) and L2 in (4, 8, 16, 32) and b >= 1
        assert (s_tot & (s_tot - 1) == 0) and 2 * s_tot <= 256
        assert all(w1[i] != INV[w1[(i + 1) % L1]] for i in range(L1))
        assert all(w2[i] != INV[w2[(i + 1) % L2]] for i in range(L2))
        assert all(B[i] != INV[B[i + 1]] for i in range(b - 1))
        assert B[0] != w1[0] and B[0] != INV[w1[-1]]
        assert w2[0] != INV[B[-1]] and w2[-1] != B[-1]
        u, vec = 0, (0,) * beta
        v_c1 = []
        for ch in w1:
            v_c1.append((u, vec)); u, vec = step_v(u, vec, ch)
        assert u == 0 and lat.contains(vec)
        u, vec = 0, (0,) * beta
        v_B = []
        for ch in B:
            u, vec = step_v(u, vec, ch); v_B.append((u, vec))
        ue, ve = u, vec
        v_c2 = []
        for ch in w2:
            v_c2.append((u, vec)); u, vec = step_v(u, vec, ch)
        assert u == ue and lat.contains(tuple(vec[k] - ve[k] for k in range(beta)))
        return v_c1 + v_B + v_c2[1:], 2 * s_tot

    def check_U3(lat, w1, s_ext, q0s, q2s):
        assert len(w1) == 4 and all(w1[i] != INV[w1[(i + 1) % 4]] for i in range(4))
        u, vec = 0, (0,) * beta
        v1 = []
        for ch in w1:
            v1.append((u, vec)); u, vec = step_v(u, vec, ch)
        assert u == 0 and lat.contains(vec)
        for i in range(4):
            assert s_ext[i] != w1[i] and s_ext[i] != INV[w1[(i - 1) % 4]]
        ext = [step_v(v1[i][0], v1[i][1], s_ext[i]) for i in range(4)]
        assert q0s[1] != INV[q0s[0]] and q0s[3] != INV[q0s[2]]
        assert q2s[1] != INV[q2s[0]] and q2s[3] != INV[q2s[2]]
        p0a = step_v(ext[0][0], ext[0][1], q0s[0]); z0a = step_v(p0a[0], p0a[1], q0s[1])
        p0b = step_v(ext[0][0], ext[0][1], q0s[2]); z0b = step_v(p0b[0], p0b[1], q0s[3])
        p2a = step_v(ext[1][0], ext[1][1], q2s[0]); z2a = step_v(p2a[0], p2a[1], q2s[1])
        p2b = step_v(ext[1][0], ext[1][1], q2s[2]); z2b = step_v(p2b[0], p2b[1], q2s[3])
        for z, targ in [(z0a, ext[2]), (z0b, ext[2]), (z2a, ext[3]), (z2b, ext[3])]:
            assert z[0] == targ[0] and lat.contains(tuple(z[1][k] - targ[1][k] for k in range(beta)))
        return v1 + [ext[0], p0a, ext[2], p0b] + [ext[1], p2a, ext[3], p2b]

    l1_map = {}
    for nd in cert["level1_nodes"]:
        lat = LatSymPy(nd["hnf"], beta)
        assert inv_close_sympy(lat, [], mats).key == lat.key, "Nodo Nivel 1 no Q-invariante!"
        l1_map[lat.key] = (lat, nd)
    assert () in l1_map

    leaves_list = []
    max_b = 0
    for key, (lat, nd) in l1_map.items():
        kind = nd["kind"]
        if kind == "finite_leaf":
            assert lat.rank == beta, f"Hoja de rango incompleto {lat.rank} < {beta}!"
            leaves_list.append(lat)
            continue
        elif kind == "handcuff":
            all_v, bd = check_handcuff(lat, nd["w1"], nd["B"], nd["w2"])
            max_b = max(max_b, bd)
        elif kind == "U3":
            all_v = check_U3(lat, nd["w1"], nd["s_ext"], nd["q0_steps"], nd["q2_steps"])
            max_b = max(max_b, 16)
        else:
            raise AssertionError(f"Tipo desconocido {kind}")

        seen_diff = set()
        for i in range(len(all_v)):
            for j in range(i + 1, len(all_v)):
                if all_v[i][0] == all_v[j][0]:
                    diff = tuple(all_v[i][1][k] - all_v[j][1][k] for k in range(beta))
                    assert not lat.contains(diff), "Colisión dentro de M en Nivel 1!"
                    if diff not in seen_diff:
                        seen_diff.add(diff)
                        ch = inv_close_sympy(lat, [diff], mats, full_group=True)
                        if not is_pruned(ch):
                            assert ch.key in l1_map, f"Falta hijo no podado en {binfo['name']}!"

    # Verificar TODAS las resoluciones finitas
    fin_res = cert["finite_resolutions"]
    fin_keys = {}
    n_l2, max_l2_n, max_l2_L = 0, 0, 0
    for hnf_str, res in fin_res.items():
        lat = LatSymPy(json.loads(hnf_str), beta)
        fin_keys[lat.key] = res
        mode = res["mode"]
        if mode == "U3":
            all_v = check_U3(lat, res["w1"], res["s_ext"], res["q0_steps"], res["q2_steps"])
            for i in range(12):
                for j in range(i + 1, 12):
                    if all_v[i][0] == all_v[j][0]:
                        assert not lat.contains(tuple(all_v[i][1][k] - all_v[j][1][k] for k in range(beta)))
            max_b = max(max_b, 16)
        elif mode == "handcuff":
            all_v, bd = check_handcuff(lat, res["w1"], res["B"], res["w2"])
            for i in range(len(all_v)):
                for j in range(i + 1, len(all_v)):
                    if all_v[i][0] == all_v[j][0]:
                        assert not lat.contains(tuple(all_v[i][1][k] - all_v[j][1][k] for k in range(beta)))
            max_b = max(max_b, bd)
        elif mode == "level2_K_inv":
            z0 = (0,) * beta
            verts = [(0, z0)]
            vid = {(0, z0): 0}
            qq = deque(verts)
            while qq:
                u, v = qq.popleft()
                for s in ALPH:
                    nu, nv = step_v(u, v, s)
                    nv = lat.reduce(nv)
                    if (nu, nv) not in vid:
                        vid[(nu, nv)] = len(verts); verts.append((nu, nv)); qq.append((nu, nv))
            trans_f = {i: {s: vid[(step_v(u, v, s)[0], lat.reduce(step_v(u, v, s)[1]))] for s in ALPH}
                       for i, (u, v) in enumerate(verts)}
            nn, mL = verificar_nivel2_IT(trans_f, res)
            n_l2 += 1
            max_l2_n = max(max_l2_n, nn)
            max_l2_L = max(max_l2_L, mL)
            max_b = max(max_b, mL)
        else:
            raise AssertionError(f"Modo desconocido {mode}")

    # Verificar exhaustivamente todos los superretículos Q-invariantes de cada hoja finita
    for lat0 in leaves_list:
        pivs = [pv for _, pv, _ in lat0.piv_rows]
        reps = [()]
        for p in pivs:
            reps = [r + (x,) for r in reps for x in range(p)]
        singles = {}
        for r in reps:
            if any(r):
                c = inv_close_sympy(lat0, [r], mats)
                if c.key != lat0.key and not is_pruned(c):
                    singles[c.key] = c
        valid_sups = {}
        if not is_pruned(lat0):
            valid_sups[lat0.key] = lat0
        qq = deque(valid_sups.values())
        s_list = list(singles.values())
        while qq:
            cur = qq.popleft()
            for sl in s_list:
                nxt = LatSymPy(list(cur.key) + list(sl.key), beta)
                if nxt.key not in valid_sups and not is_pruned(nxt):
                    valid_sups[nxt.key] = nxt
                    qq.append(nxt)
        for vk in valid_sups:
            assert vk in fin_keys, f"Falta superretículo en finite_resolutions de {binfo['name']}!"

    print(f"[SYMPY OK] {os.path.basename(ruta_json):<36}: lvl1={len(l1_map):<3} (hojas={len(leaves_list):<2}), "
          f"fin={len(fin_res):<2}, lvl2={n_l2:<2} (maxN={max_l2_n}, maxL<={max_l2_L}), cota<={max_b} ({time.time()-t0:.2f}s)", flush=True)


def main():
    t0 = time.time()
    archivos = sorted(glob.glob(os.path.join(DATOS, "cert_dl3_IT_*.json")))
    assert archivos, "No se encontraron certificados cert_dl3_IT_*.json!"
    for ruta in archivos:
        verificar_cert_IT_archivo(ruta)
    print(f"\n[TODO OK] {len(archivos)}/{len(archivos)} certificados JSON de DL3-IT verificados independientemente con SymPy en {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
