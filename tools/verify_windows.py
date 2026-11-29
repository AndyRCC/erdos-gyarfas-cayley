"""
verify_windows.py — Verifier of (1) the 5 finite tori, (2) the 13 window certificates without wrap-around and (3) the
taxonomy of all lattices H in Z^2 (every H is covered).
"""
import json
import os
import sys
from collections import deque
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402
import verify_multigraph_certificates as MG  # noqa: E402
from verify_tree_certificates import chequear_base  # noqa: E402
from verify_block_c import RAIZ, candidato, recorrer  # noqa: E402

INV = MG.INV
DAT = os.path.join(RAIZ, "data")

# ---------------------------------------------------------------- (1) toros
MG.BASES.update({
    "T9": ((3, 3), (1, 0), (0, 1)),
    "T12a": ((12,), (1,), (4,)),
    "T12b": ((12,), (2,), (3,)),
    "T12c": ((3, 4), (1, 0), (0, 1)),
    "T16": ((4, 4), (1, 0), (0, 1)),
})

# ---------------------------------------------------------------- (2) ventanas: (modulos, x, y) en coordenadas
VENT = {
    "A3_B2_infinite": ((2, 0), (1, 0), (0, 1)),
    "U1_win4_infinite": ((0,), (1,), (2,)),
    "U2_win2_infinite": ((0, 2), (1, 0), (1, 1)),
    "Z2_G2_infinite": ((0, 0), (1, 0), (0, 1)),
    "Cyl_3_0_infinite": ((0, 3), (0, 1), (1, 0)),
    "Cyl_4_0_infinite": ((0, 4), (0, 1), (1, 0)),
    "Cyl_3_1_infinite": ((0,), (1,), (-3,)),
    "Cyl_4_1_infinite": ((0,), (1,), (-4,)),
    "Cyl_3_2_infinite": ((0,), (2,), (-3,)),
    "Cyl_4_3_infinite": ((0,), (3,), (-4,)),
    "Cyl_3_3_infinite": ((0, 3), (1, 0), (-1, 1)),
    "Cyl_4_4_infinite": ((0, 4), (1, 0), (-1, 1)),
    "Cyl_4_2_infinite": ((0, 2), (1, 0), (-2, 1)),
}


class Ventana:
    def __init__(self, nombre):
        self.nombre = nombre
        self.mods, xb, yb = VENT[nombre]
        C = json.load(open(os.path.join(DAT, f"cert_f8_{nombre}.json"), encoding="utf-8"))
        self.C, self.G = C, C["graph"]
        G = self.G
        self.n, self.beta = G["n"], G["beta"]
        self.verts = [self.red(tuple(v)) for v in G["verts"]]
        assert len(set(self.verts)) == self.n
        self.pos = {v: i for i, v in enumerate(self.verts)}
        self.sbar = {"x": xb, "X": tuple(-a for a in xb), "y": yb, "Y": tuple(-a for a in yb)}
        self.aristas = [tuple(a) for a in G["edges"]]
        self.ev = [list(v) for v in G["edge_vec"]]
        # todas las aristas entre vertices de W (subgrafo inducido etiquetado) y SOLO esas
        esperado = set()
        for v in self.verts:
            for s in "xy":
                w = self.suma(v, self.sbar[s])
                if w in self.pos:
                    esperado.add((self.pos[v], s, self.pos[w]))
        dado = set()
        self.ext = {}
        for e, (u, s, v, s2) in enumerate(G["edge_labels"]):
            assert self.aristas[e] == (u, v) and s2 == INV[s]
            dado.add((u, s, v) if s in "xy" else (v, s2, u))
            for clave, val in (((u, s), (e, 1)), ((v, s2), (e, -1))):
                assert clave not in self.ext
                self.ext[clave] = val
            assert self.suma(self.verts[u], self.sbar[s]) == self.verts[v], "arista mal etiquetada"
        assert dado == esperado and len(dado) == len(self.aristas), "W no es el subgrafo inducido etiquetado"
        assert self.beta == len(self.aristas) - self.n + 1
        chequear_base(self.n, self.aristas, self.ev, self.beta)
        # levantamientos a Z^2 por BFS (sumas de exponentes) y reticulo de relaciones H_W
        lev = {0: (0, 0)}
        cola = deque([0])
        rel = []
        while cola:
            u = cola.popleft()
            for s in "xXyY":
                if (u, s) not in self.ext:
                    continue
                e, d = self.ext[(u, s)]
                w = self.aristas[e][1] if d == 1 else self.aristas[e][0]
                paso = {"x": (1, 0), "X": (-1, 0), "y": (0, 1), "Y": (0, -1)}[s]
                lw = (lev[u][0] + paso[0], lev[u][1] + paso[1])
                if w in lev:
                    dlt = (lw[0] - lev[w][0], lw[1] - lev[w][1])
                    if dlt != (0, 0):
                        rel.append(dlt)
                else:
                    lev[w] = lw
                    cola.append(w)
        assert len(lev) == self.n, "W no es conexo"
        self.lev = [lev[i] for i in range(self.n)]
        self.HW = R.hnf(rel, 2)
        assert self.verts[0] == self.red(tuple(0 for _ in self.mods))

    def red(self, v):
        return tuple((a % m) if m else a for a, m in zip(v, self.mods))

    def suma(self, a, b):
        return self.red(tuple(p + q for p, q in zip(a, b)))

    def cadena(self, d):
        """1-cadena (coeficiente por arista) del ciclo con homologia d."""
        coef = [0] * len(self.aristas)
        cam = MG.Base.camino_arbol(self, 0, 0) if False else None
        del cam
        arbol = [i for i, v in enumerate(self.ev) if not any(v)]
        ady = {v: [] for v in range(self.n)}
        for i in arbol:
            a, b = self.aristas[i]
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
            return pasos
        for e, v in enumerate(self.ev):
            if not any(v):
                continue
            k = v.index(1)
            if d[k] == 0:
                continue
            u, w = self.aristas[e]
            coef[e] += d[k]
            for ee, s in camino(w, u):
                coef[ee] += d[k] * s
        return coef

    def trasladar(self, coef, g):
        """homologia del traslado por g de la cadena, o None si sale de W."""
        h = [0] * self.beta
        for e, c in enumerate(coef):
            if c == 0:
                continue
            u, s, v, s2 = self.G["edge_labels"][e]
            u2 = self.suma(self.verts[u], g)
            if u2 not in self.pos or (self.pos[u2], s) not in self.ext:
                return None
            e2, d2 = self.ext[(self.pos[u2], s)]
            for i in range(self.beta):
                h[i] += c * d2 * self.ev[e2][i]
        return tuple(h)

    def verificar(self):
        b = self.beta
        # conmutadores (4 orientaciones) en todo vertice donde quepan, y F_simple
        conm = set()
        for v0 in range(self.n):
            for pal in ("XYxy", "xyXY", "XyxY", "xYXy"):
                v, pasos, ok = v0, [], True
                for s in pal:
                    if (v, s) not in self.ext:
                        ok = False
                        break
                    e, d = self.ext[(v, s)]
                    pasos.append((e, d))
                    v = self.aristas[e][1] if d == 1 else self.aristas[e][0]
                if ok and v == v0:
                    _, hs = recorrer(self.aristas, self.ev, b, v0, pasos)
                    if any(hs[-1]):
                        conm.add(R.canon(hs[-1]))
        assert conm, "W no contiene ningun ciclo conmutador"
        F = set()
        for u in range(self.n):
            for s1, s2 in (("x", "X"), ("y", "Y")):
                if (u, s1) in self.ext and (u, s2) in self.ext:
                    e1, d1 = self.ext[(u, s1)]
                    e2, d2 = self.ext[(u, s2)]
                    w1 = self.aristas[e1][1] if d1 == 1 else self.aristas[e1][0]
                    w2 = self.aristas[e2][1] if d2 == 1 else self.aristas[e2][0]
                    if w1 == w2:
                        F.add(R.canon(tuple(d1 * p - d2 * q for p, q in zip(self.ev[e1], self.ev[e2]))))
        difs = {self.red(tuple(p - q for p, q in zip(a, c))) for a in self.verts for c in self.verts}
        nodos = {nd["id"]: nd for nd in self.C["nodes"]}
        raiz = nodos[self.C["root_id"]]
        assert R.hnf([tuple(r) for r in raiz["M"]], b) == ()
        podas = {"conmutador": 0, "simplicidad": 0}
        ramas = 0
        hijos_de, pend, vistos = {}, [raiz["id"]], set()
        while pend:
            i = pend.pop()
            if i in vistos:
                continue
            vistos.add(i)
            nd = nodos[i]
            H = R.hnf([tuple(r) for r in nd["M"]], b)
            fs, D, _ = candidato(self.G, nd)
            for f in fs:
                assert R.contiene(H, f), f"nodo {i}: f(W) no esta en M"
            hijos = [br["child_id"] for br in nd.get("branches", [])]
            Hh = {c: R.hnf([tuple(r) for r in nodos[c]["M"]], b) for c in hijos}
            usados = set()
            for d in D:
                cad = self.cadena(d)
                tras = [t for t in (self.trasladar(cad, g) for g in difs) if t is not None]
                assert R.canon(tuple(d)) in {R.canon(t) for t in tras}
                N = R.hnf(list(H) + tras, b)
                if any(R.contiene(N, v) for v in conm):
                    podas["conmutador"] += 1
                    continue
                if any(R.contiene(N, f) for f in F):
                    podas["simplicidad"] += 1
                    continue
                ok = [c for c in hijos if R.incluido(Hh[c], N)]
                assert ok, f"{self.nombre} nodo {i}: d = {d} no se poda ni tiene hijo"
                usados.add(ok[0])
                ramas += 1
            hijos_de[i] = usados
            pend.extend(usados)
        color = {}

        def dfs(u):
            color[u] = 1
            for w in hijos_de[u]:
                assert color.get(w) != 1
                if w not in color:
                    dfs(w)
            color[u] = 2
        dfs(raiz["id"])
        return {"ventana": self.nombre, "H_W": self.HW, "n": self.n, "beta": b, "nodos": f"{len(vistos)}/{len(nodos)}",
                "podas": podas, "por hijo": ramas, "conmutadores": len(conm), "F_simple": len(F)}


# ---------------------------------------------------------------- (3) taxonomia
SIM = [lambda a, b: (a, b), lambda a, b: (-a, b), lambda a, b: (a, -b), lambda a, b: (-a, -b),
       lambda a, b: (b, a), lambda a, b: (-b, a), lambda a, b: (b, -a), lambda a, b: (-b, -a)]


def nucleo(mods, xb, yb):
    """H = {(a, b) : a x + b y = 0 en Gbar}."""
    orden = 1
    for m in mods:
        orden *= m
    gens = [(a, b) for a in range(-orden, orden + 1) for b in range(-orden, orden + 1)
            if all((a * p + b * q) % m == 0 for p, q, m in zip(xb, yb, mods))]
    return R.hnf(gens, 2)


def taxonomia(ventanas):
    finitos = {k: nucleo(*v) for k, v in MG.BASES.items() if k not in ("N2",)}
    finitos.update({"K5": nucleo((5,), (1,), (2,)), "K222": nucleo((6,), (1,), (2,)),
                    "K44": nucleo((4, 2), (1, 0), (1, 1))})
    fin_sim = {}
    for k, Hc in finitos.items():
        for f in SIM:
            fin_sim.setdefault(R.hnf([f(*r) for r in Hc], 2), k)
    # cota de determinante: fuera de ella, la ventana del vector corto minimo siempre se sumerge
    B = 32
    for V in ventanas:
        if len(V.HW) == 1:
            v = V.HW[0]
            for p, q in product(V.lev, V.lev):
                dl = (p[0] - q[0], p[1] - q[1])
                B = max(B, abs(v[0] * dl[1] - v[1] * dl[0]))
    cubierto = {}
    sin = []
    total = 0
    for a in range(1, B + 1):
        for c in range(1, B // a + 1):
            for bb in range(c):
                H = R.hnf([(a, bb), (0, c)], 2)
                total += 1
                if any(R.contiene(H, v) for v in ((1, 0), (0, 1), (1, 1), (1, -1))):
                    cubierto["A1/A2 (a mano)"] = cubierto.get("A1/A2 (a mano)", 0) + 1
                    continue
                if H in fin_sim:
                    k = "base finita " + fin_sim[H]
                    cubierto[k] = cubierto.get(k, 0) + 1
                    continue
                hecho = None
                for V in ventanas:
                    for f in SIM:
                        if all(R.contiene(H, f(*r)) for r in V.HW):
                            levs = [R.reducir(H, f(*p)) for p in V.lev]
                            if len(set(levs)) == len(levs):
                                hecho = "ventana " + V.nombre
                                break
                    if hecho:
                        break
                if hecho:
                    cubierto[hecho] = cubierto.get(hecho, 0) + 1
                else:
                    sin.append(H)
    print(f"   taxonomia: cota de determinante B = {B}; {total} reticulos de rango 2 con det <= {B}")
    for k, v in sorted(cubierto.items()):
        print(f"      {k:<38} {v}")
    print(f"   SIN CUBRIR: {len(sin)} {sin[:10]}")
    return B, sin


def main():
    for t in ("T9", "T12a", "T12b", "T12c", "T16"):
        Bs = MG.Base(t)
        print("  ", Bs.verificar())
    vs = []
    for nombre in VENT:
        V = Ventana(nombre)
        print("  ", V.verificar())
        vs.append(V)
    _, sin = taxonomia(vs)
    assert not sin, f"taxonomia con huecos: {sin}"


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
