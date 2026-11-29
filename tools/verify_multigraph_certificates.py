"""
verify_multigraph_certificates.py — Verifier of the figure-eight certificates on Cayley multigraphs Y = Cay(Gbar, {x, X, y, Y}) of abelian
groups (with parallel edges): N_2 (A2, d = 2), the small A3 bases, U1_C7, U1_C8, U2_C8 and the tori.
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

INV = {"x": "X", "X": "x", "y": "Y", "Y": "y"}

# (modulos de Gbar, x, y) de cada base
BASES = {
    "N2": ((2,), (1,), (1,)),
    "C4_22": ((2, 2), (1, 0), (0, 1)),
    "M4dbl": ((4,), (2,), (1,)),
    "M6dbl": ((6,), (3,), (1,)),
    "M8dbl": ((8,), (4,), (1,)),
    "P3dbl": ((2, 3), (1, 0), (0, 1)),
    "P4dbl": ((2, 4), (1, 0), (0, 1)),
    "P5dbl": ((2, 5), (1, 0), (0, 1)),
    "P6dbl": ((2, 6), (1, 0), (0, 1)),
    "U1_C7": ((7,), (1,), (2,)),
    "U1_C8": ((8,), (1,), (2,)),
    "U2_C8": ((8,), (1,), (3,)),          # Cay(C8, {+-1, +-3}) (U2 ciclico con N = 4; como grafo, K_{4,4})
}


class Base:
    def __init__(self, nombre):
        self.nombre = nombre
        self.mods, xb, yb = BASES[nombre]
        C = json.load(open(os.path.join(RAIZ, "data", f"cert_f8_{nombre}.json"), encoding="utf-8"))
        self.C = C
        G = C["graph"]
        self.G = G
        self.n, self.beta = G["n"], G["beta"]
        self.aristas = [tuple(a) for a in G["edges"]]
        self.ev = [list(v) for v in G["edge_vec"]]
        self.sbar = {"x": xb, "X": self.neg(xb), "y": yb, "Y": self.neg(yb)}
        # extremos: (vertice, letra) -> (arista, sentido)
        self.ext = {}
        for e, (u, s, v, s2) in enumerate(G["edge_labels"]):
            assert self.aristas[e] == (u, v) and s2 == INV[s], "etiquetas inconsistentes"
            for clave, val in (((u, s), (e, 1)), ((v, s2), (e, -1))):
                assert clave not in self.ext, "dos aristas con el mismo extremo etiquetado"
                self.ext[clave] = val
        assert len(self.ext) == 4 * self.n, "cada vertice debe tener exactamente los 4 pasos x, X, y, Y"
        # etiquetado por BFS y chequeo de que Y = Cay(Gbar, S)
        cero = tuple(0 for _ in self.mods)
        self.lab = {0: cero}
        cola = deque([0])
        while cola:
            v = cola.popleft()
            for s in "xXyY":
                e, d = self.ext[(v, s)]
                w = self.aristas[e][1] if d == 1 else self.aristas[e][0]
                esp = self.suma(self.lab[v], self.sbar[s])
                if w in self.lab:
                    assert self.lab[w] == esp, "Y no es el multigrafo de Cayley esperado"
                else:
                    self.lab[w] = esp
                    cola.append(w)
        orden = 1
        for m in self.mods:
            orden *= m
        assert len(self.lab) == self.n == orden and len(set(self.lab.values())) == orden
        self.pos = {g: v for v, g in self.lab.items()}
        assert self.beta == len(self.aristas) - self.n + 1
        chequear_base(self.n, self.aristas, self.ev, self.beta)

    def suma(self, a, b):
        return tuple((p + q) % m for p, q, m in zip(a, b, self.mods))

    def neg(self, a):
        return tuple((-p) % m for p, m in zip(a, self.mods))

    def paso(self, v, s):
        e, d = self.ext[(v, s)]
        return (e, d), (self.aristas[e][1] if d == 1 else self.aristas[e][0])

    def letra(self, v, paso):
        e, d = paso
        u, s, w, s2 = self.G["edge_labels"][e]
        return s if d == 1 else s2

    def camino_arbol(self, u, w):
        arbol = [i for i, v in enumerate(self.ev) if not any(v)]
        ady = {v: [] for v in range(self.n)}
        for i in arbol:
            a, b = self.aristas[i]
            ady[a].append((b, i, 1))
            ady[b].append((a, i, -1))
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

    def matriz_traslacion(self, g):
        cols = [None] * self.beta
        for e, v in enumerate(self.ev):
            if not any(v):
                continue
            k = v.index(1)
            u, w = self.aristas[e]
            pasos = [(e, 1)] + self.camino_arbol(w, u)
            # como letras desde u
            letras, vv = [], u
            for p in pasos:
                letras.append(self.letra(vv, p))
                ee, d = p
                vv = self.aristas[ee][1] if d == 1 else self.aristas[ee][0]
            # imagen: misma secuencia de letras desde u + g
            v0 = self.pos[self.suma(self.lab[u], g)]
            img, vv = [], v0
            for s in letras:
                p, vv = self.paso(vv, s)
                img.append(p)
            _, hs = recorrer(self.aristas, self.ev, self.beta, v0, img)
            cols[k] = hs[-1]
        return [[cols[j][i] for j in range(self.beta)] for i in range(self.beta)]

    def h_paso(self, p):
        e, d = p
        return tuple(d * c for c in self.ev[e])

    def verificar(self):
        b = self.beta
        Mx = self.matriz_traslacion(self.sbar["x"])
        My = self.matriz_traslacion(self.sbar["y"])

        def mm(A, B):
            return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(b)) for j in range(b)) for i in range(b))
        I = tuple(tuple(int(i == j) for j in range(b)) for i in range(b))
        grupo, cola = {I}, [I]
        while cola:
            A = cola.pop()
            for B in (Mx, My):
                Cm = mm(A, B)
                if Cm not in grupo:
                    grupo.add(Cm)
                    cola.append(Cm)
        # v_conm
        v, pasos = 0, []
        for s in "XYxy":
            p, v = self.paso(v, s)
            pasos.append(p)
        assert v == 0
        _, hc = recorrer(self.aristas, self.ev, self.beta, 0, pasos)
        vconm = hc[-1]
        assert any(vconm)
        # F_simple: pares de pasos distintos desde un mismo vertice con el mismo destino
        F = set()
        for u in range(self.n):
            for s1 in "xXyY":
                for s2 in "xXyY":
                    if s1 < s2 and self.sbar[s1] == self.sbar[s2]:
                        p1, _ = self.paso(u, s1)
                        p2, _ = self.paso(u, s2)
                        F.add(R.canon(tuple(a - c for a, c in zip(self.h_paso(p1), self.h_paso(p2)))))
        Fg = {R.canon(tuple(f)) for f in self.G.get("F_simple", [])}
        coincide = ("M_x, M_y iguales" if [list(r) for r in Mx] == self.G["M_x"] and [list(r) for r in My] == self.G["M_y"]
                    else "M distintas", "v_conm igual" if R.canon(vconm) == R.canon(tuple(self.G["v_comm"])) else "v_conm DISTINTO",
                    "F_simple igual" if F == Fg else f"F_simple distinto ({len(F)} vs {len(Fg)})")
        nodos = {nd["id"]: nd for nd in self.C["nodes"]}
        raiz = nodos[self.C["root_id"]]
        assert R.hnf([tuple(r) for r in raiz["M"]], b) == ()
        podas = Counter()
        ramas = 0
        hijos_de, pend, vistos = {}, [raiz["id"]], set()
        largos = set()
        while pend:
            i = pend.pop()
            if i in vistos:
                continue
            vistos.add(i)
            nd = nodos[i]
            H = R.hnf([tuple(r) for r in nd["M"]], b)
            fs, D, (tipo, L) = candidato(self.G, nd)
            largos.add(L)
            for f in fs:
                assert R.contiene(H, f), f"nodo {i}: f(W) no esta en M"
            hijos = [br["child_id"] for br in nd.get("branches", [])]
            Hh = {c: R.hnf([tuple(r) for r in nodos[c]["M"]], b) for c in hijos}
            usados = set()
            for d in D:
                N = R.hnf(list(H) + [aplicar(g, d) for g in grupo], b)
                if R.contiene(N, vconm):
                    podas["conmutador"] += 1
                    continue
                if any(R.contiene(N, f) for f in F):
                    podas["simplicidad"] += 1
                    continue
                ok = [c for c in hijos if R.incluido(Hh[c], N)]
                assert ok, f"nodo {i}: d = {d} no se poda ni tiene hijo"
                usados.add(ok[0])
                ramas += 1
            hijos_de[i] = usados
            pend.extend(usados)
        color = {}
        sys.setrecursionlimit(10000)

        def dfs(u):
            color[u] = 1
            for w in hijos_de[u]:
                assert color.get(w) != 1, "ciclo en el arbol"
                if w not in color:
                    dfs(w)
            color[u] = 2
        dfs(raiz["id"])
        self.grupo, self.vconm, self.F = grupo, vconm, F
        return {"base": self.nombre, "beta": b, "|<Mx,My>|": len(grupo), "vs ": coincide,
                "nodos": f"{len(vistos)}/{len(nodos)}", "podas": dict(podas), "por hijo": ramas, "largos": sorted(largos)}

    # ------------------------------------------------------------ navegacion en un grupo real
    def navegar(self, Gr, x, y, imagen):
        X, Y = Gr.inv(x), Gr.inv(y)
        letra_g = {"x": x, "X": X, "y": y, "Y": Y}
        assert imagen(x) == self.sbar["x"] and imagen(y) == self.sbar["y"]

        def prod(ls):
            g = Gr.e()
            for L in ls:
                g = Gr.mul(g, L)
            return g
        # representantes por BFS en Y
        rep = {0: Gr.e()}
        cola = deque([0])
        while cola:
            v = cola.popleft()
            for s in "xy":
                _, w = self.paso(v, s)
                if w not in rep:
                    rep[w] = Gr.mul(rep[v], letra_g[s])
                    cola.append(w)
        for v, g in rep.items():
            assert imagen(g) == self.lab[v]

        def palabra(v, pasos):
            out = []
            for p in pasos:
                out.append(letra_g[self.letra(v, p)])
                e, d = p
                v = self.aristas[e][1] if d == 1 else self.aristas[e][0]
            return out
        phi = [None] * self.beta
        for e, v in enumerate(self.ev):
            if not any(v):
                continue
            u, w = self.aristas[e]
            pal = prod(palabra(u, [(e, 1)] + self.camino_arbol(w, u)))
            assert imagen(pal) == self.lab[0]
            phi[v.index(1)] = Gr.mul(Gr.mul(rep[u], pal), Gr.inv(rep[u]))

        def ev_phi(d):
            r = Gr.e()
            for k, c in enumerate(d):
                r = Gr.mul(r, potencia(Gr, phi[k], c))
            return r

        def verts(pal):
            g, vs = Gr.e(), []
            for L in pal:
                vs.append(g)
                g = Gr.mul(g, L)
            return vs, g
        nodos = {nd["id"]: nd for nd in self.C["nodes"]}
        i = self.C["root_id"]
        for _ in range(500):
            nd = nodos[i]
            for r in nd["M"]:
                assert ev_phi(r) == Gr.e(), "el reticulo del nodo no esta en L"
            _, D, (tipo, L) = candidato(self.G, nd)
            if not [d for d in D if ev_phi(d) == Gr.e()]:
                if tipo == "translate":
                    vs, fin = verts(palabra(nd["start_v"], nd["steps"]))
                    assert fin == Gr.e() and len(set(vs)) == L
                    g = vs[nd["shift_step"]]
                    assert len(set(vs) & {Gr.mul(g, u) for u in vs}) == 1
                else:
                    v1, f1 = verts(palabra(nd["start_v"], nd["steps1"]))
                    v2, f2 = verts(palabra(nd["start_v"], nd["steps2"]))
                    assert f1 == f2 == Gr.e() and len(set(v1)) == len(set(v2)) == L and set(v1) & set(v2) == {Gr.e()}
                return (i, tipo, L)
            ok = [br["child_id"] for br in nd.get("branches", [])
                  if all(ev_phi(r) == Gr.e() for r in nodos[br["child_id"]]["M"])]
            assert ok, "el grupo cae en una poda: no deberia pasar"
            i = ok[0]
        raise AssertionError("navegacion demasiado larga")


class SobreAbeliano:
    """K = (Z_m)^k x| (C_n1 x C_n2), con P1, P2 (acciones de los generadores) que conmutan."""

    def __init__(self, m, mods, Ps):
        self.m, self.mods, self.k = m, mods, len(Ps[0])
        I = tuple(tuple(int(i == j) for j in range(self.k)) for i in range(self.k))
        self.pot = []
        for P, n in zip(Ps, mods):
            lst = [I]
            for _ in range(n):
                lst.append(self._mm(lst[-1], P))
            assert lst[n] == I
            self.pot.append(lst)
        if len(Ps) == 2:
            assert self._mm(Ps[0], Ps[1]) == self._mm(Ps[1], Ps[0])

    def _mm(self, A, B):
        k = self.k
        return tuple(tuple(sum(A[i][t] * B[t][j] for t in range(k)) % self.m for j in range(k)) for i in range(k))

    def act(self, g, v):
        for gi, lst in zip(g, self.pot):
            M = lst[gi]
            v = tuple(sum(M[i][j] * v[j] for j in range(self.k)) % self.m for i in range(self.k))
        return v

    def mul(self, a, b):
        (v, g), (w, h) = a, b
        return (tuple((p + q) % self.m for p, q in zip(v, self.act(g, w))),
                tuple((p + q) % n for p, q, n in zip(g, h, self.mods)))

    def inv(self, a):
        v, g = a
        gi = tuple((-p) % n for p, n in zip(g, self.mods))
        return (tuple((-p) % self.m for p in self.act(gi, v)), gi)

    def e(self):
        return ((0,) * self.k, tuple(0 for _ in self.mods))


class CiclicaExt:
    """K = A0 . C_n con y^... generador g, g^n = b0 (posiblemente no escindida); envuelve residuals_a1.Ext."""

    def __init__(self, m, U, n, b0):
        from residuals_a1 import Ext
        self.E = Ext(m, U, n, b0)

    def mul(self, a, b):
        return self.E.mul(a, b)

    def inv(self, a):
        return self.E.inv(a)

    def e(self):
        return self.E.e()


def grupos_para(base, rng, cuantos):
    mods, xb, yb = BASES[base.nombre]
    out = []
    intentos = 0
    while len(out) < cuantos and intentos < 20000:
        intentos += 1
        m = rng.choice([2, 3, 4, 5, 7, 8, 9])
        k = rng.choice([1, 2])
        mats = [tuple(tuple(rng.randrange(m) for _ in range(k)) for _ in range(k)) for _ in mods]
        try:
            if len(mods) == 1 and rng.random() < 0.5:
                from residuals_a1 import fijos
                fx = fijos(m, [list(r) for r in mats[0]], k)
                Gr = CiclicaExt(m, [list(r) for r in mats[0]], mods[0], rng.choice(fx))
                im = lambda g: (g[1],)  # noqa: E731
                tipo = "no escindida" if Gr.E.b0 != (0,) * k else "escindida"
            else:
                Gr = SobreAbeliano(m, mods, mats)
                im = lambda g: g[1]  # noqa: E731
                tipo = "escindida"
        except AssertionError:
            continue
        if isinstance(Gr, CiclicaExt):
            x = (tuple(rng.randrange(m) for _ in range(k)), xb[0])
            y = (tuple(rng.randrange(m) for _ in range(k)), yb[0])
        else:
            x = (tuple(rng.randrange(m) for _ in range(k)), xb)
            y = (tuple(rng.randrange(m) for _ in range(k)), yb)
        S = [x, Gr.inv(x), y, Gr.inv(y)]
        if len(set(S)) < 4 or Gr.mul(x, y) == Gr.mul(y, x):
            continue
        out.append((tipo, Gr, x, y, im))
    return out


def main(cuantos=40, semilla=7):
    rng = random.Random(semilla)
    total = 0
    for nombre in BASES:
        B = Base(nombre)
        print("  ", B.verificar())
        hojas = Counter()
        tipos = Counter()
        for tipo, Gr, x, y, im in grupos_para(B, rng, cuantos):
            hojas[B.navegar(Gr, x, y, im)] += 1
            tipos[tipo] += 1
        total += sum(hojas.values())
        print(f"      grupos reales: {sum(hojas.values())} ({dict(tipos)}), figure-eight comprobada en el grupo, "
              f"{len(hojas)} hojas distintas")
    print(f"   total: {total} grupos reales")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
