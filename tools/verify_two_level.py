"""
verify_two_level.py — Two-level verifier of the cubic certificates data/cert_dl3_*.json: rebuilds Y = Cay(Q), a basis of H_1,
the matrices of Q, prunings, collisions, children by Q-closure, every Q-invariant superlattice of each finite
leaf, the S_3 equivalences, X_L (checking that it is a Cayley graph), the K-action, the Level 2 trees and
the ladder window W_lad(9).
Usage: python tools/verify_two_level.py [IT] [names...]
"""
import json
import os
import sys
from collections import deque
from fractions import Fraction
from itertools import permutations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# imagenes de a, b, c en Q = F_2^r para cada base de tipo III (a = b en C4^(2,1) sin perdida de generalidad)
ALFABETOS = {"III": ("abc", {"a": "a", "b": "b", "c": "c"}), "IT": ("xXt", {"x": "X", "X": "x", "t": "t"})}


def tipo_IT(nombre):
    """(modulos de Q, imagen de x, imagen de t) para las bases de tipo IT: Q = C_d (M_d) o C_d x C_2 (P_d)."""
    if nombre == "theta3":
        return (2,), (1,), (1,)
    if nombre == "C4(2,1)":
        return (2, 2), (1, 0), (0, 1)
    if nombre[0] == "M":
        d = int(nombre[1:])
        return (d,), (1,), (d // 2,)
    if nombre[0] == "P":
        d = int(nombre[1:])
        return (d, 2), (1, 0), (0, 1)
    raise ValueError(nombre)


TIPOS_III = {
    "theta3": {"a": (1,), "b": (1,), "c": (1,)},
    "C4(2,1)": {"a": (1, 0), "b": (1, 0), "c": (0, 1)},
    "K4": {"a": (1, 0), "b": (0, 1), "c": (1, 1)},
    "Q3": {"a": (1, 0, 0), "b": (0, 1, 0), "c": (0, 0, 1)},
}


def potencia_de_2(n):
    return n >= 1 and n & (n - 1) == 0


def suma(u, v):
    return tuple(a + b for a, b in zip(u, v))


def resta(u, v):
    return tuple(a - b for a, b in zip(u, v))


def aplicar(T, v):
    return tuple(sum(T[i][j] * v[j] for j in range(len(v))) for i in range(len(T)))


def inversa_entera(P):
    """Inversa de una matriz unimodular (Gauss-Jordan con fracciones; exige entradas enteras)."""
    n = len(P)
    A = [[Fraction(x) for x in fila] + [Fraction(int(i == j)) for j in range(n)] for i, fila in enumerate(P)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    inv = [[A[i][n + j] for j in range(n)] for i in range(n)]
    assert all(x.denominator == 1 for fila in inv for x in fila), "la base no es unimodular"
    return [[int(x) for x in fila] for fila in inv]


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def cerrar(H, vecs, mats, n):
    """Menor reticulo que contiene a H y vecs y es invariante por las matrices dadas."""
    L = R.hnf(list(H) + [tuple(v) for v in vecs], n)
    while True:
        nuevo = R.hnf(list(L) + [aplicar(T, r) for T in mats for r in L], n)
        if nuevo == L:
            return L
        L = nuevo


def clave(H):
    return json.dumps([list(r) for r in H])


def hnf_json(filas, n):
    return R.hnf([tuple(r) for r in filas], n)


# ------------------------------------------------------------------ grafo etiquetado con homologia
class GrafoH:
    """Grafo de Cayley etiquetado (letras involutivas o pares x/X) con un sistema de coordenadas de H_1:
    vec[(u, s)] en Z^beta, antisimetrico. Se verifica que la homologia inducida es un isomorfismo."""

    def __init__(self, n, trans, inv, alfabeto, vec, beta):
        self.n, self.trans, self.inv, self.alf, self.vec, self.beta = n, trans, inv, alfabeto, vec, beta
        for u in range(n):
            for s in alfabeto:
                w = trans[u][s]
                assert trans[w][inv[s]] == u, "trans no es simetrica"
                assert vec[(w, inv[s])] == tuple(-a for a in vec[(u, s)]), "edge_vec no es antisimetrico"
        n_aristas = n * len(alfabeto) // 2
        assert beta == n_aristas - n + 1, "beta incorrecto"
        # arbol BFS propio y ciclos fundamentales (como palabras desde 0)
        self.camino = {0: ""}
        cola = deque([0])
        arbol = set()
        while cola:
            u = cola.popleft()
            for s in alfabeto:
                w = trans[u][s]
                if w not in self.camino:
                    self.camino[w] = self.camino[u] + s
                    arbol.add((u, s))
                    arbol.add((w, inv[s]))
                    cola.append(w)
        assert len(self.camino) == n, "grafo no conexo"
        self.ciclos = []
        vistas = set()
        for u in range(n):
            for s in alfabeto:
                if (u, s) in arbol or (u, s) in vistas:
                    continue
                w = trans[u][s]
                vistas.add((u, s))
                vistas.add((w, inv[s]))
                self.ciclos.append(self.camino[u] + s + self.palabra_inversa(self.camino[w]))
        assert len(self.ciclos) == beta
        P = [self.recorrer(0, c)[-1][1] for c in self.ciclos]       # filas = phi(c_j)
        self.P = [list(col) for col in zip(*P)]                     # columnas = phi(c_j)
        self.Pinv = inversa_entera(self.P)

    def palabra_inversa(self, w):
        return "".join(self.inv[s] for s in reversed(w))

    def recorrer(self, u, palabra, h=None):
        h = tuple([0] * self.beta) if h is None else h
        pos = [(u, h)]
        for s in palabra:
            h = suma(h, self.vec[(u, s)])
            u = self.trans[u][s]
            pos.append((u, h))
        return pos

    def matriz_de(self, imagen_ciclo):
        """Matriz T con T phi(c_j) = phi(imagen(c_j)) para todo ciclo fundamental."""
        cols = [imagen_ciclo(c) for c in self.ciclos]
        Img = [list(col) for col in zip(*cols)]
        return mat_mul(Img, self.Pinv)

    def matriz_traslacion(self, g_inicio):
        """Accion en H_1 de un automorfismo que preserva etiquetas y manda 0 a g_inicio."""
        return self.matriz_de(lambda c: resta(self.recorrer(g_inicio, c)[-1][1], self.recorrer(g_inicio, "")[0][1]))


def colisiones(pos, M):
    """D = diferencias de levantamientos de vertices de base repetidos (canonicas, sin repetir).
    Devuelve (D, falla) con falla = True si alguna diferencia ya esta en M."""
    por_u = {}
    for u, h in pos:
        por_u.setdefault(u, []).append(h)
    D = set()
    for hs in por_u.values():
        for i in range(len(hs)):
            for j in range(i + 1, len(hs)):
                D.add(R.canon(resta(hs[j], hs[i])))
    falla = any(R.contiene(M, d) for d in D)
    return sorted(D), falla


def mismo_vertice(p, q, M):
    return p[0] == q[0] and R.contiene(M, resta(p[1], q[1]))


# ------------------------------------------------------------------ testigos del Nivel 1
def testigo_esposas(G, nd, M):
    """Esposas (C_L1, B_b, C_L2) del Lema I'. Devuelve (vertices, cota) o lanza AssertionError."""
    w1, B, w2 = nd["w1"], nd["B"], nd["w2"]
    L1, L2, b = len(w1), len(w2), len(B)
    assert (L1, L2, b) == (int(nd["L1"]), int(nd["L2"]), int(nd["b"]))
    assert potencia_de_2(L1) and potencia_de_2(L2) and L1 >= 4 and L2 >= 4 and b >= 1
    s = L1 + L2 + 2 * b
    assert potencia_de_2(s), "L1 + L2 + 2b no es potencia de 2"
    cota = 2 * s
    assert cota <= int(nd["bound"])
    c1 = G.recorrer(0, w1)
    assert mismo_vertice(c1[0], c1[-1], M), "w1 no cierra mod M"
    pb = G.recorrer(0, B)
    c2 = G.recorrer(pb[-1][0], w2, pb[-1][1])
    assert mismo_vertice(c2[0], c2[-1], M), "w2 no cierra mod M"
    return c1[:-1] + pb[1:] + c2[1:-1], cota


def testigo_U3(G, nd, M):
    """Ventana U3: Q1 = w1 (4-ciclo), aristas externas v_i -> ext_i, Q0 entre ext0 y ext2 (dos caminos de
    largo 2), Q2 entre ext1 y ext3. Los 12 vertices deben ser distintos."""
    w1 = nd["w1"]
    assert len(w1) == 4
    q1 = G.recorrer(0, w1)
    assert mismo_vertice(q1[0], q1[-1], M), "Q1 no cierra"
    v = q1[:4]
    ext = []
    for i, s in enumerate(nd["s_ext"]):
        ext.append(G.recorrer(v[i][0], s, v[i][1])[-1])
    verts = list(v) + list(ext)
    for (i, j), pasos in (((0, 2), nd["q0_steps"]), ((1, 3), nd["q2_steps"])):
        s0a, s0b, s1a, s1b = pasos
        for x, y in ((s0a, s0b), (s1a, s1b)):
            cam = G.recorrer(ext[i][0], x + y, ext[i][1])
            assert mismo_vertice(cam[-1], ext[j], M), "un lado de Q0/Q2 no cierra"
            verts.append(cam[1])
    assert len(verts) == 12
    return verts, 16


TESTIGOS = {"handcuff": testigo_esposas, "U3": testigo_U3}


# ------------------------------------------------------------------ base de Nivel 1
class Base:
    def __init__(self, base, tipo, fam="III"):
        n, beta = base["n_verts"], base["beta"]
        self.fam = fam
        trans = {int(u): dict(v) for u, v in base["trans"].items()}
        vec = {}
        for k, v in base["edge_vec"].items():
            u, s = k.split(",")
            vec[(int(u), s)] = tuple(v)
        alf, inv = ALFABETOS[fam]
        self.alf, self.inv = alf, inv
        self.G = GrafoH(n, trans, inv, alf, vec, beta)
        self.n, self.beta = n, beta
        # (1) es Cay(Q, S) con las imagenes del tipo
        if fam == "III":
            img = TIPOS_III[tipo]
            mods = tuple([2] * len(img["a"]))
        else:
            mods, xi, ti = tipo_IT(tipo)
            img = {"x": xi, "X": tuple((-a) % m for a, m in zip(xi, mods)), "t": ti}
        r = len(mods)
        orden_Q = 1
        for m in mods:
            orden_Q *= m
        elem = {}
        for w, pal in self.G.camino.items():
            e = tuple([0] * r)
            for s in pal:
                e = tuple((x + y) % m for x, y, m in zip(e, img[s], mods))
            elem[w] = e
        assert len(set(elem.values())) == n == orden_Q, "la base no es Cay(Q)"
        for u in range(n):
            for s in alf:
                assert elem[trans[u][s]] == tuple((x + y) % m for x, y, m in zip(elem[u], img[s], mods))
        self.elem = elem
        # (2) accion de Q: traslacion u -> g + u (preserva etiquetas)
        self.mats = [self.G.matriz_traslacion(g) for g in range(n)]
        self.mats_gemini_coinciden = [list(map(list, T)) for T in self.mats] == base["action_mats"]
        # (3) podas propias: conmutadores de los generadores (K abeliano sii todos estan en L) y digonos
        #     s . inv(s') para s != s' con la misma imagen en Q (s = s' en K: colapso de D-III / D-IT)
        pares_conm = ("abab", "acac", "bcbc") if fam == "III" else ("xtXt",)
        self.conm = []
        for w in pares_conm:
            p = self.G.recorrer(0, w)
            assert p[-1][0] == 0
            self.conm.append(p[-1][1])
        self.F = []
        for i, s1 in enumerate(alf):
            for s2 in alf[i + 1:]:
                if img[s1] == img[s2]:
                    p = self.G.recorrer(0, s1 + inv[s2])
                    assert p[-1][0] == 0
                    self.F.append(p[-1][1])
        # (4) matrices de S3 (solo theta3: las permutaciones de etiquetas son automorfismos de Y)
        self.S3 = []
        if tipo == "theta3" and fam == "III":
            for perm in permutations("abc"):
                pi = dict(zip("abc", perm))
                T = self.G.matriz_de(lambda c: self.G.recorrer(0, "".join(pi[s] for s in c))[-1][1])
                self.S3.append(T)

    def podado(self, L):
        if any(R.contiene(L, f) for f in self.F):
            return "simple"
        if all(R.contiene(L, c) for c in self.conm):
            return "abeliano"
        return None

    def cierre(self, H, vecs):
        return cerrar(H, vecs, self.mats, self.beta)

    def invariante(self, H):
        return all(R.contiene(H, aplicar(T, r)) for T in self.mats for r in H)


# ------------------------------------------------------------------ Nivel 2
class Nivel2:
    """Cay(K) con K-accion propia. `trans` dado (X16) o reconstruido desde (base, L)."""

    def __init__(self, obj, base=None, L=None, trans_dado=None, fam="III"):
        if base is not None:
            fam = base.fam
        alf, inv = ALFABETOS[fam]
        self.alf = alf
        if trans_dado is None:
            # derivado: vertices (u, h mod L); BFS desde (0, 0) en el orden de letras
            G = base.G
            ini = (0, R.reducir(L, tuple([0] * base.beta)))
            num = {ini: 0}
            orden = [ini]
            cola = deque([ini])
            while cola:
                u, h = cola.popleft()
                for s in alf:
                    w = (G.trans[u][s], R.reducir(L, suma(h, G.vec[(u, s)])))
                    if w not in num:
                        num[w] = len(orden)
                        orden.append(w)
                        cola.append(w)
            n = len(orden)
            trans = {}
            for i, (u, h) in enumerate(orden):
                trans[i] = {s: num[(G.trans[u][s], R.reducir(L, suma(h, G.vec[(u, s)])))] for s in alf}
        else:
            trans = {int(u): dict(v) for u, v in trans_dado.items()}
            n = len(trans)
        assert n == int(obj["n_verts"]), f"n_verts {n} != {obj['n_verts']}"
        self.n = n
        # sistema de coordenadas del certificado (arbol / co-arbol) en MI numeracion
        arbol = [tuple(e) for e in obj["tree_edges"]]
        coarbol = [tuple(e) for e in obj["cotree_edges"]]
        beta = int(obj["beta"])
        assert len(coarbol) == beta == 3 * n // 2 - n + 1
        und = set()
        for u, s in arbol + coarbol:
            w = trans[u][s]
            e = frozenset([(u, s), (w, inv[s])])
            assert e not in und, "arista repetida en arbol/co-arbol"
            und.add(e)
        assert len(und) == 3 * n // 2, "arbol + co-arbol no cubren las aristas"
        # el arbol es generador (n - 1 aristas y conexo)
        assert len(arbol) == n - 1
        ady = {u: [] for u in range(n)}
        for u, s in arbol:
            ady[u].append(trans[u][s])
            ady[trans[u][s]].append(u)
        vis = {0}
        cola = deque([0])
        while cola:
            u = cola.popleft()
            for w in ady[u]:
                if w not in vis:
                    vis.add(w)
                    cola.append(w)
        assert len(vis) == n, "tree_edges no es arbol generador"
        vec = {}
        for u in range(n):
            for s in alf:
                vec[(u, s)] = tuple([0] * beta)
        for i, (u, s) in enumerate(coarbol):
            e = [0] * beta
            e[i] = 1
            vec[(u, s)] = tuple(e)
            vec[(trans[u][s], inv[s])] = tuple(-x for x in e)
        self.G = GrafoH(n, trans, inv, alf, vec, beta)
        self.beta = beta
        # automorfismos izquierdos: lambda_g(h) = destino de camino(h) desde g
        self.es_cayley = True
        gens = [trans[0][s] for s in alf]
        for g in range(n):
            lam = {h: self._destino(g, pal) for h, pal in self.G.camino.items()}
            if sorted(lam.values()) != list(range(n)) or any(
                    lam[trans[h][s]] != trans[lam[h]][s] for h in range(n) for s in alf):
                self.es_cayley = False
                break
        self.gens = gens
        self.gen_imgs_coinciden = list(map(int, obj.get("gen_imgs0", gens))) == gens
        self.mats = [self.G.matriz_traslacion(g) for g in gens] if self.es_cayley else []

    def _destino(self, g, pal):
        for s in pal:
            g = self.G.trans[g][s]
        return g

    def verificar_arbol(self, nodos):
        beta = self.beta
        tabla = {}
        for nd in nodos:
            tabla[hnf_json(nd["hnf"], beta)] = nd
        assert () in tabla, "falta la raiz M2 = 0"
        pend, vistos, maxL = [()], set(), 0
        while pend:
            H = pend.pop()
            if H in vistos:
                continue
            vistos.add(H)
            assert all(R.contiene(H, aplicar(T, r)) for T in self.mats for r in H), "M2 no es K-invariante"
            nd = tabla[H]
            w = nd["walk"]
            assert potencia_de_2(len(w)) and len(w) >= 4
            pos = self.G.recorrer(0, w)
            assert mismo_vertice(pos[0], pos[-1], H), "la caminata no cierra mod M2"
            D, falla = colisiones(pos[:-1], H)
            assert not falla, "colision dentro de M2"
            maxL = max(maxL, len(w))
            for d in D:
                hijo = cerrar(H, [d], self.mats, beta)
                assert hijo in tabla, f"falta el hijo de d = {d}"
                pend.append(hijo)
        return len(vistos), maxL


# ------------------------------------------------------------------ superreticulos Q-invariantes
def superreticulos_invariantes(H, base):
    n = base.beta
    assert R.rango(H) == n
    vistos = {H}
    cola = deque([H])
    while cola:
        L = cola.popleft()
        piv = [L[i][i] for i in range(n)]
        reps = [()]
        for i in range(n):
            reps = [e + (k,) for e in reps for k in range(piv[i])]
        for g in reps:
            if not any(g):
                continue
            L2 = base.cierre(L, [g])
            if L2 not in vistos:
                vistos.add(L2)
                cola.append(L2)
    return vistos


# ------------------------------------------------------------------ verificacion de un certificado
def verificar_resolucion(base, L, res, tabla_res, stats, prof=0):
    modo = res["mode"]
    if modo in TESTIGOS:
        verts, cota = TESTIGOS[modo](base.G, res, L)
        _, falla = colisiones(verts, L)
        assert not falla, f"testigo finito {modo} con colision en L = {L}"
        stats["cota"] = max(stats["cota"], cota)
    elif modo == "s3_equiv":
        assert prof == 0
        objetivo = hnf_json(json.loads(res["target"]), base.beta)
        imgs = [R.hnf([aplicar(T, r) for r in L], base.beta) for T in base.S3]
        assert objetivo in imgs, "el objetivo no es imagen de L por S3"
        assert [list(map(int, f)) for f in res["mat"]] in [list(map(list, T)) for T in base.S3], \
            "la matriz del certificado no esta en mi S3"
        obj = tabla_res[clave(objetivo)]
        assert obj["mode"] != "s3_equiv"
        verificar_resolucion(base, objetivo, obj, tabla_res, stats, prof + 1)
    elif modo == "Y_metabelian":
        # X_L = K_{3,3}: el certificado del Teorema M (data/cert_Y_K33.json) cubre TODO
        # cubrimiento abeliano de K_{3,3}, sin hipotesis de invariancia (hijos M + <d>), cota 32.
        assert res["graph"] == "K3,3"
        assert es_K33(base, L), "X_L no es K_{3,3}"
        stats["cota"] = max(stats["cota"], 32)
    elif modo == "level2_K_inv":
        X = Nivel2(res, base=base, L=L)
        if not X.es_cayley:
            stats["no_cayley"] += 1
            return
        nn, maxL = X.verificar_arbol(res["nodes"])
        stats["nivel2"] += 1
        stats["nodos2"] += nn
        stats["cota"] = max(stats["cota"], maxL)
    else:
        raise AssertionError(f"modo desconocido {modo}")
    stats["modos"][modo] = stats["modos"].get(modo, 0) + 1


def es_K33(base, L):
    G = base.G
    ini = (0, R.reducir(L, tuple([0] * base.beta)))
    num, orden, cola = {ini: 0}, [ini], deque([ini])
    ady = {}
    while cola:
        u, h = cola.popleft()
        ady[(u, h)] = []
        for s in "abc":
            w = (G.trans[u][s], R.reducir(L, suma(h, G.vec[(u, s)])))
            ady[(u, h)].append(w)
            if w not in num:
                num[w] = len(orden)
                orden.append(w)
                cola.append(w)
    if len(orden) != 6:
        return False
    color = {ini: 0}
    for v in orden:
        for w in ady[v]:
            if w in color and color[w] == color[v]:
                return False
            color.setdefault(w, 1 - color[v])
    partes = [{v for v in orden if color[v] == c} for c in (0, 1)]
    return all(len(p) == 3 for p in partes) and all(set(ady[v]) == partes[1 - color[v]] for v in orden)


def verificar_certificado(ruta, tipo, fam="III"):
    C = json.load(open(ruta, encoding="utf-8"))
    assert C["schema"] == f"dl3_{fam}_two_level_v1"
    base = Base(C["base"], tipo, fam)
    beta = base.beta
    tabla = {}
    for nd in C["level1_nodes"]:
        H = hnf_json(nd["hnf"], beta)
        assert H not in tabla, "nodo repetido"
        tabla[H] = nd
    tabla_res = C["finite_resolutions"]
    stats = {"nodos1": 0, "hojas": 0, "superret": 0, "podados_sup": 0, "cota": 0, "nivel2": 0, "nodos2": 0,
             "modos": {}, "no_cayley": 0, "podas_hijo": 0}
    assert () in tabla
    pend, vistos = [()], set()
    while pend:
        H = pend.pop()
        if H in vistos:
            continue
        vistos.add(H)
        assert base.invariante(H), "nodo no Q-invariante"
        assert base.podado(H) is None, "nodo podado listado"
        nd = tabla[H]
        stats["nodos1"] += 1
        if nd["kind"] == "finite_leaf":
            assert R.rango(H) == beta
            stats["hojas"] += 1
            for L in superreticulos_invariantes(H, base):
                if base.podado(L):
                    stats["podados_sup"] += 1
                    continue
                stats["superret"] += 1
                res = tabla_res.get(clave(L))
                assert res is not None, f"superreticulo sin resolver: {L}"
                verificar_resolucion(base, L, res, tabla_res, stats)
            continue
        verts, cota = TESTIGOS[nd["kind"]](base.G, nd, H)
        D, falla = colisiones(verts, H)
        assert not falla, f"testigo con colision dentro de M = {H}"
        stats["cota"] = max(stats["cota"], cota)
        for d in D:
            hijo = base.cierre(H, [d])
            if base.podado(hijo):
                stats["podas_hijo"] += 1
                continue
            assert hijo in tabla, f"falta el hijo de d = {d} en M = {H}"
            pend.append(hijo)
    stats["listados"] = len(tabla)
    stats["mats_Q_iguales_a_Gemini"] = base.mats_gemini_coinciden
    return stats


def verificar_X16(ruta, fam="III"):
    C = json.load(open(ruta, encoding="utf-8"))
    assert C["schema"] == f"dl3_{fam}_level2_single_v1"
    X = Nivel2(C, trans_dado=C["trans"], fam=fam)
    assert X.es_cayley
    nn, maxL = X.verificar_arbol(C["nodes"])
    return {"nodos2": nn, "cota": maxL, "n": X.n, "beta": X.beta}, X


CERTS = [("theta3", "theta3"), ("K4", "K4"), ("Q3", "Q3"), ("C421", "C4(2,1)")]
CERTS_IT = [("theta3", "theta3"), ("C421", "C4(2,1)"), ("M4", "M4"), ("P3", "P3"), ("M6", "M6"), ("P4", "P4"),
            ("M8", "M8"), ("P5", "P5"), ("M10", "M10"), ("M12", "M12"), ("M14", "M14"), ("M16", "M16"),
            ("M18", "M18"), ("P6", "P6"), ("P7", "P7"), ("P8", "P8"), ("P9", "P9")]


def main(nombres=None, fam="III"):
    import time
    ok = True
    lista = CERTS if fam == "III" else CERTS_IT
    for nombre, tipo in lista:
        if nombres and nombre not in nombres:
            continue
        t = time.time()
        ruta = os.path.join(RAIZ, "data", f"cert_dl3_{fam}_{nombre}.json")
        st = verificar_certificado(ruta, tipo, fam)
        st.pop("mats_Q_iguales_a_Gemini", None)
        print(f"{fam} {nombre:7s} OK en {time.time() - t:5.1f} s: {st}", flush=True)
    single = "X16" if fam == "III" else "A4"
    if not nombres or single in nombres:
        archivo = "cert_dl3_III_X16_A1.json" if fam == "III" else "cert_dl3_IT_A4_A1.json"
        st, _ = verificar_X16(os.path.join(RAIZ, "data", archivo), fam)
        print(f"{fam} {single:7s} OK: {st}")
    return ok


if __name__ == "__main__":
    args = sys.argv[1:]
    fam = "IT" if args and args[0] == "IT" else "III"
    if args and args[0] in ("IT", "III"):
        args = args[1:]
    main(args or None, fam)


# ------------------------------------------------------------------ ventana de escalera W_lad(k) (tipo IT)
def verificar_ventana_escalera(ruta):
    """Ventana W = [0, k] x {0, 1} de la escalera (P_d con d >= k + 1, M_d con d >= 2(k + 1)): vertice
    u = 2j + s, x: (j, s) -> (j + 1, s), t: (j, s) <-> (j, 1 - s). Arbol = fila 0 + peldanos; co-arista
    e_j = (j, 1) -x-> (j + 1, 1), asi que e_j es (salvo signo) la clase del cuadrado j.
    Semantica de un nodo M: todo L_W (= L ∩ H_1(W), L Q-invariante, K no abeliano) con M <= L_W tiene unas
    esposas del Lema I' dentro de W. Si d esta en L_W, tambien lo estan sus traslados por columnas que caben
    en W (traslacion por x en Q). Poda: e_0 en L_W sii [x, t] = e (K abeliano)."""
    C = json.load(open(ruta, encoding="utf-8"))
    assert C["schema"] == "dl3_IT_window_v1"
    k = int(C["k_squares"])
    ncol = int(C["n_cols"])
    assert ncol == k + 1
    n, beta = 2 * ncol, k
    trans, vec = {}, {}
    cero = tuple([0] * beta)
    for j in range(ncol):
        for s in (0, 1):
            u = 2 * j + s
            trans[u] = {"t": 2 * j + (1 - s)}
            vec[(u, "t")] = cero
            if j + 1 < ncol:
                trans[u]["x"] = 2 * (j + 1) + s
                e = [0] * beta
                if s == 1:
                    e[j] = 1
                vec[(u, "x")] = tuple(e)
            if j > 0:
                trans[u]["X"] = 2 * (j - 1) + s
                e = [0] * beta
                if s == 1:
                    e[j - 1] = -1
                vec[(u, "X")] = tuple(e)

    def recorrer(u, palabra, h=cero):
        pos = [(u, h)]
        for s in palabra:
            assert s in trans[u], "la caminata sale de la ventana"
            h = suma(h, vec[(u, s)])
            u = trans[u][s]
            pos.append((u, h))
        return pos

    # control: el cuadrado j recorrido x t X t desde (j, 0) tiene clase -e_j
    for j in range(k):
        p = recorrer(2 * j, "xtXt")
        assert p[-1][0] == 2 * j and p[-1][1] == tuple(-int(i == j) for i in range(beta))

    def traslados(d):
        sop = [i for i, a in enumerate(d) if a]
        out = []
        for sh in range(-min(sop), beta - max(sop)):
            v = [0] * beta
            for i in sop:
                v[i + sh] = d[i]
            out.append(tuple(v))
        return out

    e0 = tuple(int(i == 0) for i in range(beta))
    tabla = {}
    for nd in C["nodes"]:
        tabla[hnf_json(nd["hnf"], beta)] = nd
    assert () in tabla
    hijos_de, cota_max, pend, vistos, no_exactos = {}, 0, [()], set(), 0
    while pend:
        H = pend.pop()
        if H in vistos:
            continue
        vistos.add(H)
        assert not R.contiene(H, e0), "nodo podado listado"
        nd = tabla[H]
        w1, B, w2 = nd["w1"], nd["B"], nd["w2"]
        L1, L2, b = len(w1), len(w2), len(B)
        assert potencia_de_2(L1) and potencia_de_2(L2) and min(L1, L2) >= 4 and b >= 1
        s_ = L1 + L2 + 2 * b
        assert potencia_de_2(s_)
        cota_max = max(cota_max, 2 * s_)
        assert 2 * s_ <= int(nd["bound"])
        u0 = int(nd["u0"])
        c1 = recorrer(u0, w1)
        assert mismo_vertice(c1[0], c1[-1], H), "w1 no cierra"
        pb = recorrer(u0, B)
        c2 = recorrer(pb[-1][0], w2, pb[-1][1])
        assert mismo_vertice(c2[0], c2[-1], H), "w2 no cierra"
        D, falla = colisiones(c1[:-1] + pb[1:] + c2[1:-1], H)
        assert not falla, "colision dentro de M"
        hijos = set()
        for d in D:
            Mh = R.hnf(list(H) + traslados(d), beta)
            if R.contiene(Mh, e0):
                continue
            if Mh in tabla:
                hijos.add(Mh)
                continue
            cand = [Hc for Hc in tabla if Hc != H and R.incluido(Hc, Mh) and R.contiene(Hc, d)]
            assert cand, f"falta el hijo de d = {d}"
            no_exactos += 1
            hijos.add(cand[0])
        hijos_de[H] = hijos
        pend.extend(hijos)
    # aciclicidad
    color = {}

    def dfs(u):
        color[u] = 1
        for w in hijos_de[u]:
            assert color.get(w) != 1, "ciclo en el arbol"
            if w not in color:
                dfs(w)
        color[u] = 2
    sys.setrecursionlimit(10000)
    dfs(())
    return {"nodos": len(vistos), "listados": len(tabla), "cota": cota_max, "hijos_no_exactos": no_exactos}
