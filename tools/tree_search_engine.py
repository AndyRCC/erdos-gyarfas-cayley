"""
tree_search_engine.py — Search engine for proof trees over sublattices of Z^beta ('every simple regular abelian covering of Y
has a 2^k-cycle'). Exports certificates data/cert_Y_<name>.json, which both verifiers check.
"""
import json
import os
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402
from verify_tree_certificates import derivado_tiene_ciclo  # noqa: E402

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def prisma(d):
    A = [(i, (i + 1) % d) for i in range(d)] + [(d + i, d + (i + 1) % d) for i in range(d)] + [(i, d + i) for i in range(d)]
    return R.Multigrafo(f"P{d}", 2 * d, A)


def mobius(d):
    A = [(i, (i + 1) % d) for i in range(d)] + [(i, i + d // 2) for i in range(d // 2)]
    return R.Multigrafo(f"M{d}" if d != 6 else "K33", d, A)


def theta3():
    return R.Multigrafo("theta3", 2, [(0, 1), (0, 1), (0, 1)])


def c4_21():
    # 4-ciclo 0-1-2-3 con las aristas 0=1 y 2=3 dobles
    return R.Multigrafo("C4_21", 4, [(0, 1), (0, 1), (1, 2), (2, 3), (2, 3), (3, 0)])


GRAFOS = {"C4_21": c4_21, "P3": lambda: prisma(3), "K33": lambda: mobius(6), "M8": lambda: mobius(8), "P5": lambda: prisma(5),
          "M10": lambda: mobius(10), "theta3": theta3, "Q3": lambda: prisma(4), "K4": lambda: mobius(4)}


# ------------------------------------------------------------------ caminatas
def medias_caminatas(Y, inicio, largo):
    """Caminatas sin retroceso desde 'inicio' de largo exacto: (extremo, homologia, pasos)."""
    res = []
    pasos = []

    def dfs(v, h):
        if len(pasos) == largo:
            res.append((v, tuple(h), tuple(pasos)))
            return
        for e, w, s in Y.inc[v]:
            if pasos and pasos[-1][0] == e and pasos[-1][1] == -s:
                continue
            pasos.append((e, s))
            dfs(w, [a + s * b for a, b in zip(h, Y.edge_vec[e])])
            pasos.pop()

    dfs(inicio, [0] * Y.beta)
    return res


def pool_de_palabras(Y, largos=(4, 8, 16), inicios=None):
    pool = {}
    for v0 in (inicios if inicios is not None else range(Y.n)):
        for L in largos:
            for (v, h, pasos) in medias_caminatas(Y, v0, L):
                if v != v0:
                    continue
                r = R.analizar_caminata(Y, v0, list(pasos))
                if r is None:
                    continue
                f, D = r
                clave = (R.canon(f), D)
                if clave not in pool or len(pasos) < len(pool[clave][1]):
                    pool[clave] = (v0, pasos, f, D)
    return list(pool.values())


def palabras_32(Y, H, maximo=4000):
    """Palabras de largo 32 que cierran modulo M (HNF H), por encuentro a medio camino desde 0."""
    medias = medias_caminatas(Y, 0, 16)
    grupos = defaultdict(list)
    for v, h, pasos in medias:
        grupos[(v, R.reducir(H, h))].append(pasos)
    out = []
    for lista in grupos.values():
        for i in range(len(lista)):
            for j in range(len(lista)):
                if i == j:
                    continue
                P, Q = lista[i], lista[j]
                if P[-1][0] == Q[-1][0] or P[0][0] == Q[0][0]:
                    continue        # retroceso en la union (misma arista final o inicial)
                W = list(P) + [(e, -s) for (e, s) in reversed(Q)]
                r = R.analizar_caminata(Y, 0, W)
                if r is None:
                    continue
                out.append((0, tuple(W), r[0], r[1]))
                if len(out) >= maximo:
                    return out
    return out


# ------------------------------------------------------------------ arbol
class Maquina:
    def __init__(self, Y, pool):
        self.Y, self.pool = Y, pool
        self.n = Y.beta
        self.memo = {}
        self.nodos = []
        self.usar32 = 0

    def toca_F(self, H):
        return any(R.contiene(H, f) for f in self.Y.F)

    def candidatos(self, H, pool):
        res = []
        for (v0, pasos, f, D) in pool:
            if not R.contiene(H, f) or any(R.contiene(H, d) for d in D):
                continue
            hijos = {}
            for d in D:
                Hx = R.sumar(H, d, self.n)
                if not self.toca_F(Hx):
                    hijos[Hx] = d
            res.append((len(hijos), -sum(R.rango(h) for h in hijos), v0, pasos, f, D, hijos))
        res.sort(key=lambda t: (t[0], t[1], len(t[3])))
        return res

    def resolver(self, H, prof=0):
        if H in self.memo:
            return self.memo[H]
        nid = len(self.nodos)
        self.nodos.append(None)
        self.memo[H] = nid
        base = {"id": nid, "M": [list(r) for r in H] or [[0] * self.n], "rank": R.rango(H)}
        if self.toca_F(H):
            self.nodos[nid] = dict(base, kind="simplicity")
            return nid
        cands = self.candidatos(H, self.pool)
        if (not cands or cands[0][0] > 0) and R.rango(H) < self.n:
            extra = palabras_32(self.Y, H)
            if extra:
                c32 = self.candidatos(H, extra)
                if c32 and (not cands or c32[0][0] < cands[0][0]):
                    cands = c32
                    self.usar32 += 1
        if R.rango(H) == self.n and (not cands or cands[0][0] > 0) and R.det(H) <= 256:
            sup = []
            for HL in R.superreticulos(H, self.n):
                if self.toca_F(HL):
                    continue
                w = next(((v0, p) for (v0, p, f, D) in self.pool
                          if R.contiene(HL, f) and not any(R.contiene(HL, d) for d in D)), None)
                if w:
                    sup.append({"L": [list(r) for r in HL], "det": R.det(HL), "method": "word", "start_v": w[0],
                                "steps": [list(s) for s in w[1]], "length": len(w[1])})
                else:
                    Lc = derivado_tiene_ciclo(self.Y.n, self.Y.aristas, self.Y.edge_vec, self.n, HL)
                    assert Lc is not None, ("SIN CICLO <= 32", self.Y.nombre, HL)
                    sup.append({"L": [list(r) for r in HL], "det": R.det(HL), "method": "dfs", "cycle_len": Lc})
            self.nodos[nid] = dict(base, kind="full_rank", det=R.det(H), superlattices=sup)
            return nid
        if not cands:
            raise RuntimeError(f"{self.Y.nombre}: nodo sin palabra y de rango {R.rango(H)} < {self.n}: M={H}")
        k, _, v0, pasos, f, D, hijos = cands[0]
        nodo = dict(base, start_v=v0, steps=[list(s) for s in pasos], length=len(pasos), f=list(f),
                    D=[list(d) for d in sorted(D)])
        if k == 0:
            self.nodos[nid] = dict(nodo, kind="word_leaf", pruned_by_F=[list(d) for d in sorted(D)])
            return nid
        ramas = []
        for Hx, d in sorted(hijos.items()):
            cid = self.resolver(Hx, prof + 1)
            ramas.append({"d": list(d), "child_id": cid})
        self.nodos[nid] = dict(nodo, kind="branch", branches=ramas)
        return nid


def certificar(nombre):
    t0 = time.time()
    Y = GRAFOS[nombre]()
    pool = pool_de_palabras(Y, (4, 8), None) + pool_de_palabras(Y, (16,), [0])
    M = Maquina(Y, pool)
    raiz = M.resolver(())
    from collections import Counter
    tipos = Counter(nd["kind"] for nd in M.nodos)
    cert = {"graph": {"name": Y.nombre, "n": Y.n, "edges": [list(e) for e in Y.aristas], "beta": Y.beta,
                      "edge_vec": [list(v) for v in Y.edge_vec], "F_simple": [list(f) for f in Y.F]},
            "root_id": raiz,
            "summary": {"total_unique_nodes": len(M.nodos), **dict(tipos), "nodos_con_palabras_32": M.usar32,
                        "max_cycle_len": max([nd.get("length", 0) for nd in M.nodos] +
                                             [s.get("length", s.get("cycle_len", 0)) for nd in M.nodos
                                              for s in nd.get("superlattices", [])])},
            "nodes": M.nodos, "autor": "tree_search_engine.py"}
    ruta = os.path.join(RAIZ, "data", f"cert_Y_{Y.nombre}.json")
    json.dump(cert, open(ruta, "w", encoding="utf-8"))
    print(f"{Y.nombre:<7} beta={Y.beta} pool={len(pool)} nodos={len(M.nodos)} {dict(tipos)} "
          f"(nodos que usaron palabras de 32: {M.usar32}; ciclo mas largo {cert['summary']['max_cycle_len']}) "
          f"-> {os.path.basename(ruta)}  [{time.time() - t0:.0f} s]", flush=True)
    return ruta


if __name__ == "__main__":
    for nombre in sys.argv[1:] or ["P3", "K33", "M8", "P5", "M10"]:
        certificar(nombre)
