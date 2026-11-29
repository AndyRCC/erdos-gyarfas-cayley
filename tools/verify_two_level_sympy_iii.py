"""
verify_two_level_sympy_iii.py — Independent exact verifier (SymPy hermite_normal_form) of the 5 two-level certificates of DL3-III.
"""
import json
import os
import time
from collections import deque
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATOS = os.path.join(RAIZ, "data")


# ==============================================================================
# Álgebra exacta de retículos con SymPy (rápida mediante reducción por lotes)
# ==============================================================================
class LatSymPy:
    """Representación canónica de un subretículo de Z^beta vía SymPy HNF por columnas
    (más forma triangular superior por filas para test de pertenencia O(beta^2) exacto)."""
    def __init__(self, rows, beta):
        self.beta = beta
        nz = [list(map(int, r)) for r in rows if any(x != 0 for x in r)]
        if not nz:
            self.key = ()
            self.rank = 0
            self.piv_rows = ()
            return
        # SymPy HNF por columnas -> forma canónica única del retículo
        H = hermite_normal_form(sp.Matrix(nz).T)
        # Las columnas de H son una base del retículo en orden canónico de SymPy
        cols = [tuple(int(H[i, j]) for i in range(beta)) for j in range(H.cols)]
        self.key = tuple(cols)
        self.rank = len(cols)
        # Además construimos filas triangulares superiores exactas para reducción rápida O(beta^2)
        # (usando HNF de columnas con orden de filas invertido, o reducción de Euclides directa;
        # la clave canónica `self.key` SIEMPRE viene de SymPy hermite_normal_form!).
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


def inv_close_sympy(lat, vecs, mats):
    """Clausura invariante exacta por lotes usando SymPy HNF."""
    beta = lat.beta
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


def verificar_nivel2(trans, cert2):
    n = cert2["n_verts"]
    beta = cert2["beta"]
    assert len(trans) == n and beta == n // 2 + 1
    tree = [(int(u), s) for u, s in cert2["tree_edges"]]
    cotree = [(int(u), s) for u, s in cert2["cotree_edges"]]
    assert len(tree) == n - 1 and len(cotree) == beta

    # Verificar que trans es 3-regular con involuciones sin lazos ni aristas múltiples
    for u in range(n):
        nbrs = set()
        for s in ('a', 'b', 'c'):
            v = trans[u][s]
            assert v != u and trans[v][s] == u
            nbrs.add(v)
        assert len(nbrs) == 3

    edge_vec = {}
    for u, s in tree:
        v = trans[u][s]
        edge_vec[(u, s)] = (0,) * beta
        edge_vec[(v, s)] = (0,) * beta
    for i, (u, s) in enumerate(cotree):
        v = trans[u][s]
        vec = tuple(1 if k == i else 0 for k in range(beta))
        edge_vec[(u, s)] = vec
        edge_vec[(v, s)] = tuple(-x for x in vec)
    assert len(edge_vec) == 3 * n

    # Caminos en árbol generador
    tadj = {u: [] for u in range(n)}
    for u, s in tree:
        v = trans[u][s]
        tadj[u].append((v, s))
        tadj[v].append((u, s))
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
        return tpath[u] + [(u, s, v)] + [(b, l, a) for a, l, b in reversed(tpath[v])]

    # Reconstruir matrices de acción izquierda para los generadores de K
    gen_mats = []
    for g in cert2["gen_imgs0"]:
        mp = {0: g}
        qq = deque([0])
        while qq:
            u = qq.popleft()
            for s in ('a', 'b', 'c'):
                v = trans[u][s]
                w = trans[mp[u]][s]
                if v not in mp:
                    mp[v] = w
                    qq.append(v)
                else:
                    assert mp[v] == w, "No es automorfismo que preserva etiquetas!"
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
        assert L in (4, 8, 16, 32), f"Largo inválido {L}"
        max_L = max(max_L, L)
        assert all(w[i] != w[(i + 1) % L] for i in range(L)), "Retroceso en caminata Nivel 2!"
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


def verificar_cert_archivo(ruta_json):
    t0 = time.time()
    cert = json.load(open(ruta_json, encoding="utf-8"))
    if cert["schema"] == "dl3_III_level2_single_v1":
        trans = {int(u): d for u, d in cert["trans"].items()}
        nn, mL = verificar_nivel2(trans, cert)
        print(f"[SYMPY OK] {os.path.basename(ruta_json):<36}: {nn} nodos, max_ciclo<={mL} ({time.time()-t0:.2f}s)")
        return

    binfo = cert["base"]
    beta = binfo["beta"]
    trans = {int(u): d for u, d in binfo["trans"].items()}
    edge_vec = {}
    for ks, v in binfo["edge_vec"].items():
        u_s, s = ks.split(",")
        edge_vec[(int(u_s), s)] = tuple(v)
    mats = [tuple(tuple(r) for r in M) for M in binfo["action_mats"]]
    F_simple = [tuple(v) for v in binfo["F_simple"]]
    comm_vecs = [tuple(v) for v in binfo["comm_vecs"]]

    def is_pruned(lat):
        if any(lat.contains(fv) for fv in F_simple):
            return True
        if all(lat.contains(cv) for cv in comm_vecs):
            return True
        return False

    def step_v(u, vec, s):
        ev = edge_vec[(u, s)]
        return trans[u][s], tuple(vec[i] + ev[i] for i in range(beta))

    l1_map = {}
    for nd in cert["level1_nodes"]:
        lat = LatSymPy(nd["hnf"], beta)
        assert inv_close_sympy(lat, [], mats).key == lat.key, "Nodo Nivel 1 no Q-invariante!"
        l1_map[lat.key] = (lat, nd)
    assert () in l1_map

    def check_handcuff(lat, w1, B, w2):
        L1, L2, b = len(w1), len(w2), len(B)
        s_tot = L1 + L2 + 2 * b
        assert L1 in (4, 8, 16) and L2 in (4, 8, 16) and b >= 1
        assert (s_tot & (s_tot - 1) == 0) and 2 * s_tot <= 128
        assert all(w1[i] != w1[(i + 1) % L1] for i in range(L1))
        assert all(w2[i] != w2[(i + 1) % L2] for i in range(L2))
        assert all(B[i] != B[i + 1] for i in range(b - 1))
        assert B[0] != w1[0] and B[0] != w1[-1] and B[-1] != w2[0] and B[-1] != w2[-1]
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
        return v_c1 + v_B + v_c2[1:]

    def check_U3(lat, w1, s_ext, q0s, q2s):
        assert len(w1) == 4 and all(w1[i] != w1[(i + 1) % 4] for i in range(4))
        u, vec = 0, (0,) * beta
        v1 = []
        for ch in w1:
            v1.append((u, vec)); u, vec = step_v(u, vec, ch)
        assert u == 0 and lat.contains(vec)
        for i in range(4):
            assert s_ext[i] != w1[i] and s_ext[i] != w1[(i - 1) % 4]
        ext = [step_v(v1[i][0], v1[i][1], s_ext[i]) for i in range(4)]
        p0a = step_v(ext[0][0], ext[0][1], q0s[0]); z0a = step_v(p0a[0], p0a[1], q0s[1])
        p0b = step_v(ext[0][0], ext[0][1], q0s[2]); z0b = step_v(p0b[0], p0b[1], q0s[3])
        p2a = step_v(ext[1][0], ext[1][1], q2s[0]); z2a = step_v(p2a[0], p2a[1], q2s[1])
        p2b = step_v(ext[1][0], ext[1][1], q2s[2]); z2b = step_v(p2b[0], p2b[1], q2s[3])
        for z, targ in [(z0a, ext[2]), (z0b, ext[2]), (z2a, ext[3]), (z2b, ext[3])]:
            assert z[0] == targ[0] and lat.contains(tuple(z[1][k] - targ[1][k] for k in range(beta)))
        return v1 + [ext[0], p0a, ext[2], p0b] + [ext[1], p2a, ext[3], p2b]

    leaves_list = []
    for key, (lat, nd) in l1_map.items():
        kind = nd["kind"]
        if kind == "finite_leaf":
            assert lat.rank == beta, f"Hoja de rango incompleto {lat.rank} < {beta}!"
            leaves_list.append(lat)
            continue
        elif kind == "handcuff":
            all_v = check_handcuff(lat, nd["w1"], nd["B"], nd["w2"])
        elif kind == "U3":
            all_v = check_U3(lat, nd["w1"], nd["s_ext"], nd["q0_steps"], nd["q2_steps"])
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
                        ch = inv_close_sympy(lat, [diff], mats)
                        if not is_pruned(ch):
                            assert ch.key in l1_map, f"Falta hijo no podado en {binfo['name']}!"

    # Verificar TODAS las resoluciones finitas
    fin_res = cert["finite_resolutions"]
    fin_keys = {}
    n_l2, max_l2_n, max_l2_L = 0, 0, 0
    for hnf_str, res in fin_res.items():
        hnf_list = json.loads(hnf_str)
        lat = LatSymPy(hnf_list, beta)
        fin_keys[lat.key] = res
        mode = res["mode"]
        if mode == "s3_equiv":
            assert binfo["name"] == "theta3"
            M_s3 = tuple(tuple(r) for r in res["mat"])
            S3_VALID = {
                ((1, 0), (0, 1)),
                ((0, 1), (1, 0)),
                ((-1, -1), (0, 1)),
                ((0, 1), (-1, -1)),
                ((-1, -1), (1, 0)),
                ((1, 0), (-1, -1)),
            }
            assert M_s3 in S3_VALID, f"Matriz no pertenece a S_3 de theta_3: {M_s3}"
            imgs = [apply_mv(M_s3, row) for row in lat.key]
            target_lat = LatSymPy(json.loads(res["target"]), beta)
            assert LatSymPy(imgs, beta).key == target_lat.key
            assert res["target"] in fin_res and fin_res[res["target"]]["mode"] != "s3_equiv"
        elif mode == "Y_metabelian":
            assert res["graph"] == "K3,3" and binfo["name"] == "theta3" and hnf_list == [[1, 1], [0, 3]]
        elif mode == "U3":
            all_v = check_U3(lat, res["w1"], res["s_ext"], res["q0_steps"], res["q2_steps"])
            for i in range(12):
                for j in range(i + 1, 12):
                    if all_v[i][0] == all_v[j][0]:
                        assert not lat.contains(tuple(all_v[i][1][k] - all_v[j][1][k] for k in range(beta)))
        elif mode == "handcuff":
            all_v = check_handcuff(lat, res["w1"], res["B"], res["w2"])
            for i in range(len(all_v)):
                for j in range(i + 1, len(all_v)):
                    if all_v[i][0] == all_v[j][0]:
                        assert not lat.contains(tuple(all_v[i][1][k] - all_v[j][1][k] for k in range(beta)))
        elif mode == "level2_K_inv":
            z0 = (0,) * beta
            verts = [(0, z0)]
            vid = {(0, z0): 0}
            qq = deque(verts)
            while qq:
                u, v = qq.popleft()
                for s in ('a', 'b', 'c'):
                    nu, nv = step_v(u, v, s)
                    nv = lat.reduce(nv)
                    if (nu, nv) not in vid:
                        vid[(nu, nv)] = len(verts); verts.append((nu, nv)); qq.append((nu, nv))
            trans_f = {i: {s: vid[(step_v(u, v, s)[0], lat.reduce(step_v(u, v, s)[1]))] for s in ('a', 'b', 'c')}
                       for i, (u, v) in enumerate(verts)}
            nn, mL = verificar_nivel2(trans_f, res)
            n_l2 += 1
            max_l2_n = max(max_l2_n, nn)
            max_l2_L = max(max_l2_L, mL)
        else:
            raise AssertionError(f"Modo desconocido {mode}")

    # Verificar exhaustivamente que TODA hoja finita y TODOS sus superretículos Q-invariantes no podados están en fin_keys!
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

    print(f"[SYMPY OK] {os.path.basename(ruta_json):<36}: lvl1={len(l1_map):<3} (hojas={len(leaves_list):<3}), "
          f"fin_res={len(fin_res):<3}, lvl2={n_l2:<2} (maxN={max_l2_n}, maxL<={max_l2_L}) ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    for fn in (
        "cert_dl3_III_X16_A1.json",
        "cert_dl3_III_K4.json",
        "cert_dl3_III_Q3.json",
        "cert_dl3_III_C421.json",
        "cert_dl3_III_theta3.json",
    ):
        verificar_cert_archivo(os.path.join(DATOS, fn))
    print(f"\n[TODO OK] 5/5 certificados JSON de DL3-III verificados independientemente con SymPy en {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
