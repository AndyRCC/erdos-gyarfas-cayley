"""
verify_block_b_k44.py — Verifier of the figure-eight certificate of K_{4,4} = Cay(C4 x C2, {(+-1,0), (+-1,1)})
(data/cert_f8_K44.json), with pruning by the commutator.
"""
import json
import os
import random
import sys
from collections import Counter, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402
from verify_tree_certificates import chequear_base  # noqa: E402
from verify_block_c import RAIZ, aplicar, candidato, potencia, recorrer  # noqa: E402

RUTA = os.path.join(RAIZ, "data", "cert_f8_K44.json")


def suma(v, w):
    return ((v[0] + w[0]) % 4, (v[1] + w[1]) % 2)


def neg(w):
    return ((-w[0]) % 4, (-w[1]) % 2)


XB, YB = (1, 0), (1, 1)


def arbol_y_caminos(n, aristas, ev):
    arbol = [i for i, v in enumerate(ev) if not any(v)]
    ady = {v: [] for v in range(n)}
    for i in arbol:
        a, b = aristas[i]
        ady[a].append((b, i, 1))
        ady[b].append((a, i, -1))

    def camino(u, w):
        prev, cola = {u: None}, deque([u])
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
    return camino


def matriz_perm(n, aristas, ev, beta, perm):
    idx = {tuple(a): i for i, a in enumerate(aristas)}
    camino = arbol_y_caminos(n, aristas, ev)

    def imagen(paso):
        e, s = paso
        a, b = aristas[e]
        a2, b2 = perm[a], perm[b]
        return (idx[(a2, b2)], s) if (a2, b2) in idx else (idx[(b2, a2)], -s)
    cols = [None] * beta
    for e, v in enumerate(ev):
        if not any(v):
            continue
        k = v.index(1)
        a, b = aristas[e]
        z = [(e, 1)] + camino(b, a)
        _, hs = recorrer(aristas, ev, beta, perm[a], [imagen(p) for p in z])
        cols[k] = hs[-1]
    return [[cols[j][i] for j in range(beta)] for i in range(beta)]


def verificar_K44(ruta=RUTA):
    C = json.load(open(ruta, encoding="utf-8"))
    G = C["graph"]
    n, beta = G["n"], G["beta"]
    verts = [tuple(v) for v in G["vertices"]]
    assert n == 8 and sorted(verts) == sorted((i, j) for i in range(4) for j in range(2))
    pos = {v: k for k, v in enumerate(verts)}
    esperadas = {tuple(sorted((pos[v], pos[suma(v, g)]))) for v in verts for g in (XB, YB, neg(XB), neg(YB))}
    aristas = [tuple(a) for a in G["edges"]]
    assert len(aristas) == len(set(aristas)) == 16 and set(aristas) == esperadas, "el grafo no es K_{4,4}"
    ev = [list(v) for v in G["edge_vec"]]
    assert beta == len(aristas) - n + 1
    chequear_base(n, aristas, ev, beta)
    Mx = matriz_perm(n, aristas, ev, beta, [pos[suma(v, XB)] for v in verts])
    My = matriz_perm(n, aristas, ev, beta, [pos[suma(v, YB)] for v in verts])

    def mm(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(beta)) for j in range(beta)) for i in range(beta))
    I = tuple(tuple(int(i == j) for j in range(beta)) for i in range(beta))
    grupo, cola = {I}, [I]
    while cola:
        A = cola.pop()
        for B in (Mx, My):
            Cm = mm(A, B)
            if Cm not in grupo:
                grupo.add(Cm)
                cola.append(Cm)
    assert len(grupo) == 8, "<M_x, M_y> debe tener orden 8"
    idx = {}
    for i, (a, b) in enumerate(aristas):
        idx[(a, b)] = (i, 1)
        idx[(b, a)] = (i, -1)
    v, pasos = (0, 0), []
    for g in (neg(XB), neg(YB), XB, YB):
        w = suma(v, g)
        pasos.append(idx[(pos[v], pos[w])])
        v = w
    _, hc = recorrer(aristas, ev, beta, pos[(0, 0)], pasos)
    vconm = hc[-1]
    assert any(vconm)
    coincide = ("M_x, M_y iguales" if [list(r) for r in Mx] == G["M_x"] and [list(r) for r in My] == G["M_y"]
                else "M distintas", "v_conm igual" if R.canon(vconm) == R.canon(tuple(G["v_comm"])) else "v_conm distinto")
    nodos = {nd["id"]: nd for nd in C["nodes"]}
    raiz = nodos[C["root_id"]]
    assert R.hnf([tuple(r) for r in raiz["M"]], beta) == ()
    podas = ramas = 0
    hijos_de, pend, vistos = {}, [raiz["id"]], set()
    while pend:
        i = pend.pop()
        if i in vistos:
            continue
        vistos.add(i)
        nd = nodos[i]
        H = R.hnf([tuple(r) for r in nd["M"]], beta)
        fs, D, _ = candidato(G, nd)
        for f in fs:
            assert R.contiene(H, f), f"nodo {i}: f(W) no esta en M"
        hijos = [b["child_id"] for b in nd.get("branches", [])]
        Hh = {c: R.hnf([tuple(r) for r in nodos[c]["M"]], beta) for c in hijos}
        usados = set()
        for d in D:
            N = R.hnf(list(H) + [aplicar(g, d) for g in grupo], beta)
            if R.contiene(N, vconm):
                podas += 1
                continue
            ok = [c for c in hijos if R.incluido(Hh[c], N)]
            assert ok, f"nodo {i}: d = {d} no se poda ni tiene hijo"
            usados.add(ok[0])
            ramas += 1
        hijos_de[i] = usados
        pend.extend(usados)
    color = {}

    def dfs(u):
        color[u] = 1
        for w in hijos_de[u]:
            assert color.get(w) != 1, "ciclo en el arbol"
            if w not in color:
                dfs(w)
        color[u] = 2
    dfs(raiz["id"])
    return {"archivo": os.path.basename(ruta), "beta": beta, "coincide con el certificado": coincide, "nodos alcanzados": len(vistos),
            "de": len(nodos), "d podados": podas, "d por hijo": ramas}


class SobreC4xC2:
    """K = (Z_m)^k x| (C4 x C2), con P (accion de (1,0)) y Q (de (0,1)) que conmutan, P^4 = Q^2 = 1."""

    def __init__(self, m, P, Q):
        self.m, self.k = m, len(P)
        I = [[int(i == j) for j in range(self.k)] for i in range(self.k)]
        Pp = [I]
        for _ in range(3):
            Pp.append(self._mm(Pp[-1], P))
        assert self._mm(Pp[3], P) == I and self._mm(Q, Q) == I and self._mm(P, Q) == self._mm(Q, P)
        self.M = {(i, j): self._mm(Pp[i], Q if j else I) for i in range(4) for j in range(2)}

    def _mm(self, A, B):
        k = self.k
        return [[sum(A[i][t] * B[t][j] for t in range(k)) % self.m for j in range(k)] for i in range(k)]

    def act(self, g, v):
        M = self.M[g]
        return tuple(sum(M[i][j] * v[j] for j in range(self.k)) % self.m for i in range(self.k))

    def mul(self, a, b):
        (v, g), (w, h) = a, b
        return (tuple((p + q) % self.m for p, q in zip(v, self.act(g, w))), suma(g, h))

    def inv(self, a):
        v, g = a
        gi = neg(g)
        return (tuple((-p) % self.m for p in self.act(gi, v)), gi)

    def e(self):
        return ((0,) * self.k, (0, 0))


class Heis16:
    """Extension central de C4 x C2 por Z2, cociclo bilineal j*i' (nilpotente de clase 2, orden 16)."""

    def mul(self, a, b):
        (k, i, j), (k2, i2, j2) = a, b
        return ((k + k2 + j * i2) % 2, (i + i2) % 4, (j + j2) % 2)

    def inv(self, a):
        return next(b for b in [(k, i, j) for k in range(2) for i in range(4) for j in range(2)]
                    if self.mul(a, b) == self.e())

    def e(self):
        return (0, 0, 0)


def navegar_K44(Gr, x, y, imagen, ruta=RUTA):
    C = json.load(open(ruta, encoding="utf-8"))
    G = C["graph"]
    beta = G["beta"]
    verts = [tuple(v) for v in G["vertices"]]
    aristas = [tuple(a) for a in G["edges"]]
    ev = G["edge_vec"]
    X, Y = Gr.inv(x), Gr.inv(y)
    letra = {XB: x, neg(XB): X, YB: y, neg(YB): Y}
    assert imagen(x) == XB and imagen(y) == YB

    def palabra(inicio, pasos):
        v, out = inicio, []
        for e, s in pasos:
            a, b = aristas[e]
            w = b if s == 1 else a
            out.append(letra[((verts[w][0] - verts[v][0]) % 4, (verts[w][1] - verts[v][1]) % 2)])
            v = w
        return out

    def prod(ls):
        g = Gr.e()
        for L in ls:
            g = Gr.mul(g, L)
        return g
    rep = {(i, j): prod([x] * ((i - j) % 4) + [y] * j) for i in range(4) for j in range(2)}
    for v, g in rep.items():
        assert imagen(g) == v
    camino = arbol_y_caminos(8, aristas, ev)
    phi = [None] * beta
    for e, v in enumerate(ev):
        if not any(v):
            continue
        a, b = aristas[e]
        w = prod(palabra(a, [(e, 1)] + camino(b, a)))
        assert imagen(w) == (0, 0)
        g = rep[verts[a]]
        phi[v.index(1)] = Gr.mul(Gr.mul(g, w), Gr.inv(g))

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
            assert ev_phi(r) == Gr.e(), "el reticulo del nodo no esta en L"
        _, D, (tipo, L) = candidato(G, nd)
        if not [d for d in D if ev_phi(d) == Gr.e()]:
            if tipo == "translate":
                vs, fin = vertices(palabra(nd["start_v"], nd["steps"]))
                assert fin == Gr.e() and len(set(vs)) == L
                g = vs[nd["shift_step"]]
                assert len(set(vs) & {Gr.mul(g, u) for u in vs}) == 1
            else:
                v1, f1 = vertices(palabra(nd["start_v"], nd["steps1"]))
                v2, f2 = vertices(palabra(nd["start_v"], nd["steps2"]))
                assert f1 == f2 == Gr.e() and len(set(v1)) == len(set(v2)) == L and set(v1) & set(v2) == {Gr.e()}
            return i, tipo, L
        ok = [b["child_id"] for b in nd.get("branches", [])
              if all(ev_phi(r) == Gr.e() for r in nodos[b["child_id"]]["M"])]
        assert ok, "el grupo cae en una poda: no deberia pasar si K no es abeliano"
        i = ok[0]
    raise AssertionError("navegacion demasiado larga")


def main(muestras=300, semilla=5):
    print("  ", verificar_K44())
    rng = random.Random(semilla)
    casos = [("Heis16 (clase 2)", Heis16(), (0, 1, 0), (0, 1, 1), lambda g: (g[1], g[2]))]
    while len(casos) < muestras:
        p = rng.choice([3, 5, 7, 9, 13, 17])
        k = rng.choice([1, 2])
        P = [[rng.randrange(p) for _ in range(k)] for _ in range(k)]
        Q = [[rng.randrange(p) for _ in range(k)] for _ in range(k)]
        try:
            Gr = SobreC4xC2(p, P, Q)
        except AssertionError:
            continue
        x = (tuple(rng.randrange(p) for _ in range(k)), XB)
        y = (tuple(rng.randrange(p) for _ in range(k)), YB)
        if Gr.mul(x, y) == Gr.mul(y, x):
            continue
        casos.append((f"Z{p}^{k} x| (C4xC2)", Gr, x, y, lambda g: g[1]))
    hojas = Counter()
    for nombre, Gr, x, y, im in casos:
        hojas[navegar_K44(Gr, x, y, im)] += 1
    print(f"   K_(4,4): {sum(hojas.values())}/{len(casos)} grupos reales no abelianos (incluido Heis16, de clase 2) "
          f"con la figure-eight comprobada en el grupo; {len(hojas)} hojas distintas: {dict(hojas)}")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
