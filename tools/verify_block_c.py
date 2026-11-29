"""
verify_block_c.py — Verifier of the figure-eight certificates of block C of Lemma S' (data/cert_f8_*.json): the graph, the
homology basis, the group action, the candidates and the collision sets are recomputed.
"""
import json
import os
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402
from verify_tree_certificates import chequear_base  # noqa: E402

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# ------------------------------------------------------------------ grafo y homologia
def aristas_circulante(n):
    """Aristas de Cay(Z_n, {+-1, +-2}) como pares ordenados (a < b)."""
    return {tuple(sorted((v, (v + s) % n))) for v in range(n) for s in (1, 2)}


def recorrer(aristas, ev, beta, inicio, pasos):
    v, h = inicio, (0,) * beta
    vs, hs = [v], [h]
    for e, s in pasos:
        a, b = aristas[e]
        if s == 1:
            assert a == v, "paso no encadena"
            v = b
        elif s == -1:
            assert b == v, "paso no encadena"
            v = a
        else:
            raise AssertionError("signo invalido")
        h = tuple(p + s * q for p, q in zip(h, ev[e]))
        vs.append(v)
        hs.append(h)
    assert vs[-1] == inicio, "la caminata no cierra en Y"
    return vs, hs


def matriz_sigma(n, aristas, ev, beta):
    """M_sigma (convencion por columnas): columna k = f(sigma(z_k)), z_k = ciclo fundamental de e_k."""
    idx = {tuple(a): i for i, a in enumerate(aristas)}
    arbol = [i for i, v in enumerate(ev) if not any(v)]
    ady = {v: [] for v in range(n)}
    for i in arbol:
        a, b = aristas[i]
        ady[a].append((b, i, 1))
        ady[b].append((a, i, -1))

    def camino_arbol(u, w):          # pasos (e, s) de u a w por el arbol
        prev = {u: None}
        cola = deque([u])
        while cola:
            p = cola.popleft()
            for q, e, s in ady[p]:
                if q not in prev:
                    prev[q] = (p, e, s)
                    cola.append(q)
        pasos, q = [], w
        while prev[q] is not None:
            p, e, s = prev[q]
            pasos.append((e, s))
            q = p
        return list(reversed(pasos))

    def imagen(paso):                 # sigma aplicado a un paso (e, s)
        e, s = paso
        a, b = aristas[e]
        a2, b2 = (a + 1) % n, (b + 1) % n
        if (a2, b2) in idx:
            return idx[(a2, b2)], s
        return idx[(b2, a2)], -s

    cols = [None] * beta
    for e, v in enumerate(ev):
        if not any(v):
            continue
        k = v.index(1)
        a, b = aristas[e]
        z = [(e, 1)] + camino_arbol(b, a)
        _, hz = recorrer(aristas, ev, beta, a, z)
        assert hz[-1] == tuple(int(j == k) for j in range(beta))
        zs = [imagen(p) for p in z]
        _, hs = recorrer(aristas, ev, beta, (a + 1) % n, zs)
        cols[k] = hs[-1]
    return [[cols[j][i] for j in range(beta)] for i in range(beta)]   # filas


def aplicar(Mx, v):
    return tuple(sum(Mx[i][j] * v[j] for j in range(len(v))) for i in range(len(Mx)))


def mat_pow(Mx, e):
    b = len(Mx)
    P = [[int(i == j) for j in range(b)] for i in range(b)]
    for _ in range(e):
        P = [[sum(P[i][k] * Mx[k][j] for k in range(b)) for j in range(b)] for i in range(b)]
    return P


# ------------------------------------------------------------------ conjuntos D (recalculados)
def d_ciclo(vs, hs, L):
    D = set()
    for i in range(L):
        for j in range(i + 1, L):
            if vs[i] == vs[j]:
                D.add(R.canon(tuple(a - b for a, b in zip(hs[j], hs[i]))))
    return D


def candidato(G, nodo):
    """Devuelve (lista de f(W) que deben estar en L, conjunto D recalculado, descripcion)."""
    aristas, ev, beta = G["edges"], G["edge_vec"], G["beta"]
    v0 = nodo["start_v"]
    if nodo["f8_type"] == "translate":
        pasos = nodo["steps"]
        L = len(pasos)
        assert L == nodo["length"] and L in (4, 8, 16)
        vs, hs = recorrer(aristas, ev, beta, v0, pasos)
        k = nodo["shift_step"]
        assert 0 < k < L and vs[k] == v0, "el paso de traslado no vuelve a la fibra de inicio"
        s = hs[k]
        D = d_ciclo(vs, hs, L)
        for i in range(L):
            for j in range(L):
                if vs[i] == vs[j] and (i, j) != (k, 0):
                    D.add(R.canon(tuple(a - b - c for a, b, c in zip(hs[i], hs[j], s))))
        return [hs[L]], D, ("translate", L)
    if nodo["f8_type"] == "pair":
        p1, p2 = nodo["steps1"], nodo["steps2"]
        L = len(p1)
        assert L == len(p2) == nodo["length"] and L in (4, 8, 16)
        vs1, hs1 = recorrer(aristas, ev, beta, v0, p1)
        vs2, hs2 = recorrer(aristas, ev, beta, v0, p2)
        D = d_ciclo(vs1, hs1, L) | d_ciclo(vs2, hs2, L)
        for i in range(L):
            for j in range(L):
                if vs1[i] == vs2[j] and (i, j) != (0, 0):
                    D.add(R.canon(tuple(a - b for a, b in zip(hs1[i], hs2[j]))))
        return [hs1[L], hs2[L]], D, ("pair", L)
    raise AssertionError("tipo de candidato desconocido")


# ------------------------------------------------------------------ verificacion del arbol
def verificar(ruta, n_esperado):
    C = json.load(open(ruta, encoding="utf-8"))
    G = C["graph"]
    n, beta = G["n"], G["beta"]
    aristas = [tuple(a) for a in G["edges"]]
    assert n == n_esperado
    assert len(aristas) == len(set(aristas)) and set(aristas) == aristas_circulante(n), \
        "el grafo no es Cay(Z_n, {+-1, +-2})"
    ev = [list(v) for v in G["edge_vec"]]
    assert beta == len(aristas) - n + 1
    chequear_base(n, aristas, ev, beta)
    Ms = matriz_sigma(n, aristas, ev, beta)
    I = [[int(i == j) for j in range(beta)] for i in range(beta)]
    orden = next(e for e in range(1, 50) if mat_pow(Ms, e) == I)
    assert orden == n, "M_sigma debe tener orden n"
    potencias = [mat_pow(Ms, e) for e in range(n)]
    abel = [tuple(Ms[i][j] - int(i == j) for i in range(beta)) for j in range(beta)]   # columnas
    coincide = "igual" if Ms == G["M_sigma"] else (
        "traspuesta" if [list(r) for r in zip(*Ms)] == G["M_sigma"] else "distinta")

    nodos = {nd["id"]: nd for nd in C["nodes"]}
    raiz = nodos[C["root_id"]]
    Hraiz = R.hnf([tuple(r) for r in raiz["M"]], beta)
    assert Hraiz == (), "la raiz debe ser M = 0"

    def orbita_hnf(H, d):
        return R.hnf(list(H) + [aplicar(P, d) for P in potencias], beta)

    stats = {"nodos": 0, "podas": 0, "ramas": 0, "largos": set(), "tipos": {}}
    hijos_de = {}
    pendientes, vistos = [raiz["id"]], set()
    while pendientes:
        i = pendientes.pop()
        if i in vistos:
            continue
        vistos.add(i)
        nd = nodos[i]
        H = R.hnf([tuple(r) for r in nd["M"]], beta)
        fs, D, (tipo, L) = candidato(G, nd)
        stats["nodos"] += 1
        stats["largos"].add(L)
        stats["tipos"][tipo] = stats["tipos"].get(tipo, 0) + 1
        for f in fs:
            assert R.contiene(H, f), f"nodo {i}: f(W) no esta en M"
        hijos = [b["child_id"] for b in nd.get("branches", [])]
        Hh = {c: R.hnf([tuple(r) for r in nodos[c]["M"]], beta) for c in hijos}
        usados = set()
        for d in D:
            N = orbita_hnf(H, d)
            if all(R.contiene(N, a) for a in abel):
                stats["podas"] += 1
                continue
            ok = [c for c in hijos if R.incluido(Hh[c], N)]
            assert ok, f"nodo {i}: d = {d} no se poda ni tiene hijo"
            usados.add(ok[0])
            stats["ramas"] += 1
        hijos_de[i] = usados
        pendientes.extend(usados)

    # aciclicidad del grafo de hijos usados
    color = {}

    def dfs(u):
        color[u] = 1
        for w in hijos_de[u]:
            assert color.get(w) != 1, "ciclo en el arbol"
            if w not in color:
                dfs(w)
        color[u] = 2
    sys.setrecursionlimit(10000)
    dfs(raiz["id"])
    return {"archivo": os.path.basename(ruta), "beta": beta, "M_sigma coincide": coincide,
            "nodos alcanzados": stats["nodos"], "de": len(nodos), "d podados": stats["podas"],
            "d por hijo": stats["ramas"], "largos": sorted(stats["largos"]), "tipos": stats["tipos"]}


# ------------------------------------------------------------------ prueba en grupos reales
class Semidirecto:
    """K = (Z_m)^k x| C_n, generador de C_n actuando por la matriz g (g^n = 1)."""

    def __init__(self, m, g, n):
        self.m, self.n, self.k = m, n, len(g)
        self.gp = [None] * n
        P = [[int(i == j) for j in range(self.k)] for i in range(self.k)]
        for i in range(n):
            self.gp[i] = P
            P = [[sum(P[a][c] * g[c][b] for c in range(self.k)) % m for b in range(self.k)] for a in range(self.k)]
        assert P == self.gp[0], "g^n != 1"

    def mul(self, a, b):
        (v, i), (w, j) = a, b
        gw = [sum(self.gp[i][r][c] * w[c] for c in range(self.k)) % self.m for r in range(self.k)]
        return (tuple((p + q) % self.m for p, q in zip(v, gw)), (i + j) % self.n)

    def inv(self, a):
        v, i = a
        j = (-i) % self.n
        gv = [sum(self.gp[j][r][c] * v[c] for c in range(self.k)) % self.m for r in range(self.k)]
        return (tuple((-p) % self.m for p in gv), j)

    def e(self):
        return ((0,) * self.k, 0)


def potencia(Gr, a, e):
    r = Gr.e()
    b = a if e >= 0 else Gr.inv(a)
    for _ in range(abs(e)):
        r = Gr.mul(r, b)
    return r


def navegar_en_grupo(ruta, Gr, x, y, imagen):
    """imagen(g) = clase de g en K/A = Z_n. Devuelve (id de hoja, tipo, largo) de la figure-eight real."""
    C = json.load(open(ruta, encoding="utf-8"))
    G = C["graph"]
    n, beta = G["n"], G["beta"]
    aristas = [tuple(a) for a in G["edges"]]
    ev = G["edge_vec"]
    assert imagen(x) == 1 and imagen(y) == 2
    X, Y = Gr.inv(x), Gr.inv(y)
    letra = {1: x, n - 1: X, 2: y, n - 2: Y}

    def palabra(inicio, pasos):
        v, out = inicio, []
        for e, s in pasos:
            a, b = aristas[e]
            w = b if s == 1 else a
            out.append(letra[(w - v) % n])
            v = w
        return out

    def rep(u):
        return potencia(Gr, x, u)

    # phi(e_k) desde el ciclo fundamental: conjugar por el representante del vertice base
    phi = [None] * beta
    arbol = [i for i, v in enumerate(ev) if not any(v)]
    ady = {v: [] for v in range(n)}
    for i in arbol:
        a, b = aristas[i]
        ady[a].append((b, i, 1))
        ady[b].append((a, i, -1))
    for e, v in enumerate(ev):
        if not any(v):
            continue
        k = v.index(1)
        a, b = aristas[e]
        prev, cola = {b: None}, deque([b])
        while cola:
            p = cola.popleft()
            for q, ee, s in ady[p]:
                if q not in prev:
                    prev[q] = (p, ee, s)
                    cola.append(q)
        cam, q = [], a
        while prev[q] is not None:
            p, ee, s = prev[q]
            cam.append((ee, s))
            q = p
        z = [(e, 1)] + list(reversed(cam))
        w = Gr.e()
        for g in palabra(a, z):
            w = Gr.mul(w, g)
        assert imagen(w) == 0
        phi[k] = Gr.mul(Gr.mul(rep(a), w), Gr.inv(rep(a)))

    def ev_phi(d):
        r = Gr.e()
        for k, c in enumerate(d):
            r = Gr.mul(r, potencia(Gr, phi[k], c))
        return r

    def vertices(pal):
        g, vs = Gr.e(), []
        for L in pal:
            vs.append(g)
            g = Gr.mul(g, L)
        return vs, g

    nodos = {nd["id"]: nd for nd in C["nodes"]}
    i = C["root_id"]
    for _ in range(200):
        nd = nodos[i]
        for r in nd["M"]:
            assert ev_phi(r) == Gr.e(), "el reticulo del nodo no esta contenido en L"
        _, D, (tipo, L) = candidato(G, nd)
        malos = [d for d in D if ev_phi(d) == Gr.e()]
        if not malos:
            if tipo == "translate":
                vs, fin = vertices(palabra(nd["start_v"], nd["steps"]))
                assert fin == Gr.e() and len(set(vs)) == L
                g = vs[nd["shift_step"]]
                assert imagen(g) == 0
                otro = {Gr.mul(g, u) for u in vs}
                assert len(set(vs) & otro) == 1, "no es figure-eight en el grupo"
            else:
                v1, f1 = vertices(palabra(nd["start_v"], nd["steps1"]))
                v2, f2 = vertices(palabra(nd["start_v"], nd["steps2"]))
                assert f1 == f2 == Gr.e() and len(set(v1)) == len(set(v2)) == L
                assert set(v1) & set(v2) == {Gr.e()}, "no es figure-eight en el grupo"
            return i, tipo, L
        d = malos[0]
        Ms = matriz_sigma(n, aristas, ev, beta)
        N = R.hnf([tuple(r) for r in nd["M"]] + [aplicar(mat_pow(Ms, e), d) for e in range(n)], beta)
        hijos = [b["child_id"] for b in nd.get("branches", [])]
        ok = [c for c in hijos if R.incluido(R.hnf([tuple(r) for r in nodos[c]["M"]], beta), N)]
        assert ok, "el grupo cae en una poda abeliana: no deberia pasar si K no es abeliano"
        i = ok[0]
    raise AssertionError("navegacion demasiado larga")


def grupos_prueba():
    """Grupos reales no abelianos con K/A = C5 (Y = K5) o C6 (Y = K_{2,2,2})."""
    import check_optimal_bounds_16 as r8
    out = []
    # K405 = F3[t]/(Phi5) x| C5 (sin C4 ni C8)

    class K405:
        def mul(self, a, b):
            return r8.mul405(a, b)

        def inv(self, a):
            g = a
            while True:
                h = r8.mul405(g, a)
                if h == self.e():
                    return g
                g = h

        def e(self):
            return ((0, 0, 0, 0), 0)
    out.append(("K405", 5, K405(), ((0, 0, 0, 0), 1), ((1, 0, 0, 0), 2), lambda g: g[1] % 5))
    # C_p x| C5 y C_p x| C6, con varias elecciones de x e y
    for p, n in ((11, 5), (31, 5), (41, 5), (61, 5), (7, 6), (13, 6), (19, 6), (31, 6), (3, 6), (37, 6)):
        r = next(a for a in range(2, p) if pow(a, n, p) == 1 and all(pow(a, j, p) != 1 for j in range(1, n))) \
            if (p - 1) % n == 0 else p - 1          # p = 3, n = 6: accion por inversion (orden 2)
        Gr = Semidirecto(p, [[r]], n)
        for u, w in (((0,), (1,)), ((1,), (0,)), ((1,), (3 % p,))):
            out.append((f"C{p} x| C{n} (r={r}, x={u}, y={w})", n, Gr, (u, 1), (w, 2), lambda g: g[1]))
    # F_p^2 x| C5 y C6 con matrices no escalares
    for p, n, g in ((11, 5, [[0, 10], [1, 7]]), (5, 6, [[0, 4], [1, 1]]), (7, 6, [[0, 6], [1, 1]]),
                    (2, 6, [[0, 1], [1, 1]]), (3, 6, [[0, 2], [1, 0]])):
        try:
            Gr = Semidirecto(p, g, n)
        except AssertionError:
            continue
        out.append((f"F{p}^2 x| C{n} (g={g})", n, Gr, ((0, 0), 1), ((1, 0), 2), lambda h: h[1]))
    return out


def main():
    rutas = {5: os.path.join(RAIZ, "data", "cert_f8_K5.json"),
             6: os.path.join(RAIZ, "data", "cert_f8_K222.json")}
    for n, ruta in rutas.items():
        print("  ", verificar(ruta, n))
    ok = 0
    total = 0
    for nombre, n, Gr, x, y, im in grupos_prueba():
        # descartar los abelianos (x, y conmutan)
        if Gr.mul(x, y) == Gr.mul(y, x):
            continue
        total += 1
        hoja, tipo, L = navegar_en_grupo(rutas[n], Gr, x, y, im)
        ok += 1
        print(f"   {nombre}: figure-eight real ({tipo}, dos C{L}) en el nodo {hoja}")
    print(f"   grupos reales: {ok}/{total} con figure-eight comprobada multiplicando en el grupo")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
