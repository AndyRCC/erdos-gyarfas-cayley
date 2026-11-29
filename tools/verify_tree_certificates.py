"""
verify_tree_certificates.py — Verifier 1 of the tree certificates data/cert_Y_*.json. Everything is recomputed from the graph:
homology basis, voltages of the words, collision sets, children and prunings.
"""
import glob
import json
import os
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vt_graphs as vt  # noqa: E402
import lattices as R  # noqa: E402


def chequear_base(n, aristas, ev, beta):
    cero = [i for i, v in enumerate(ev) if not any(v)]
    otros = [i for i, v in enumerate(ev) if any(v)]
    assert len(cero) == n - 1, "el arbol debe tener n-1 aristas"
    padre = list(range(n))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x
    for i in cero:
        a, b = map(raiz, aristas[i])
        assert a != b, "las aristas con vector 0 tienen un ciclo"
        padre[a] = b
    assert len({raiz(v) for v in range(n)}) == 1, "las aristas con vector 0 no conectan"
    unit = sorted(tuple(ev[i]) for i in otros)
    esperado = sorted(tuple(1 if j == k else 0 for j in range(beta)) for k in range(beta))
    assert unit == esperado, "las co-aristas deben llevar e_1..e_beta"


def recalcular(aristas, ev, beta, inicio, pasos):
    v = inicio
    h = [0] * beta
    vs, hs = [v], [tuple(h)]
    for e, s in pasos:
        u, w = aristas[e]
        if s == 1:
            assert u == v, "paso no encadena"
            v = w
        else:
            assert w == v, "paso no encadena"
            v = u
        h = [a + s * b for a, b in zip(h, ev[e])]
        vs.append(v)
        hs.append(tuple(h))
    L = len(pasos)
    assert vs[-1] == inicio, "no cierra en el grafo base"
    assert L >= 4 and L & (L - 1) == 0, "largo no es potencia de 2"
    for k in range(L):
        (e1, s1), (e2, s2) = pasos[k], pasos[(k + 1) % L]
        assert not (e1 == e2 and s1 == -s2), "retroceso"
    D = set()
    for i in range(L):
        for j in range(i + 1, L):
            if vs[i] == vs[j]:
                d = tuple(a - b for a, b in zip(hs[j], hs[i]))
                assert any(d), "caminata degenerada"
                D.add(R.canon(d))
    return hs[-1], D


def toca_F(H, F):
    return any(R.contiene(H, f) for f in F)


def derivado_tiene_ciclo(n, aristas, ev, beta, HL, Lmax=32):
    """Grafo derivado finito para Z^beta / L (HNF HL de rango completo): busqueda exhaustiva."""
    elems = [()]
    for i in range(beta):
        elems = [e + (k,) for e in elems for k in range(HL[i][i])]
    elems = [R.reducir(HL, e) for e in elems]
    ix = {(v, g): k for k, (v, g) in enumerate((v, g) for v in range(n) for g in elems)}
    adj = [set() for _ in ix]
    for (u, w), vec in zip(aristas, ev):
        for g in elems:
            h = R.reducir(HL, tuple(a + b for a, b in zip(g, vec)))
            p, q = ix[(u, g)], ix[(w, h)]
            assert q not in adj[p], "cubrimiento no simple (no deberia pasar si L evita F)"
            adj[p].add(q)
            adj[q].add(p)
    adj = [list(s) for s in adj]
    cero = tuple([0] * beta)
    for v in range(n):                       # A actua transitivamente en cada fibra
        cache = {}
        L = 4
        while L <= Lmax:
            if vt.ciclo_por_vertice(adj, ix[(v, cero)], L, cache) is not None:
                break
            L *= 2
        else:
            continue
        return L
    return None


def verificar(ruta):
    d = json.load(open(ruta, encoding="utf-8"))
    g = d["graph"]
    n, aristas, ev, beta = g["n"], [tuple(e) for e in g["edges"]], [tuple(v) for v in g["edge_vec"]], g["beta"]
    assert beta == len(aristas) - n + 1
    chequear_base(n, aristas, ev, beta)
    F = set()
    for i in range(len(aristas)):
        for j in range(i + 1, len(aristas)):
            (a, b), (c, e) = aristas[i], aristas[j]
            if {a, b} == {c, e}:
                s = 1 if (a, b) == (c, e) else -1
                F.add(R.canon(tuple(x - s * y for x, y in zip(ev[i], ev[j]))))
    assert F == {R.canon(tuple(f)) for f in g["F_simple"]}, "F del certificado no coincide con el recalculado"
    nodos = {nd["id"]: nd for nd in d["nodes"]}
    raiz = d["root_id"]
    Hraiz = R.hnf([tuple(v) for v in nodos[raiz]["M"]], beta)
    assert Hraiz == (), "la raiz debe ser M = {0}"
    dep = {}
    stats = {"simplicity": 0, "word_leaf": 0, "branch": 0, "full_rank": 0, "superreticulos": 0, "max_largo": 0}
    cola = deque([raiz])
    vistos = set()
    while cola:
        i = cola.popleft()
        if i in vistos:
            continue
        vistos.add(i)
        nd = nodos[i]
        H = R.hnf([tuple(v) for v in nd["M"]], beta)
        k = nd["kind"]
        stats[k] += 1
        dep[i] = []
        if k == "simplicity":
            assert toca_F(H, F), f"nodo {i}: hoja de simplicidad que no toca F"
            continue
        if k == "full_rank":
            assert R.rango(H) == beta, f"nodo {i}: no es de rango completo"
            for HL in R.superreticulos(H, beta):
                if toca_F(HL, F):
                    continue
                Lc = derivado_tiene_ciclo(n, aristas, ev, beta, HL)
                assert Lc is not None, f"nodo {i}: superreticulo {HL} SIN ciclo <= 32"
                stats["superreticulos"] += 1
                stats["max_largo"] = max(stats["max_largo"], Lc)
            continue
        f, D = recalcular(aristas, ev, beta, nd["start_v"], [tuple(p) for p in nd["steps"]])
        stats["max_largo"] = max(stats["max_largo"], len(nd["steps"]))
        assert R.contiene(H, f), f"nodo {i}: f no esta en M"
        assert not any(R.contiene(H, x) for x in D), f"nodo {i}: D toca M"
        hijos = []
        if k == "branch":
            for b in nd["branches"]:
                hijos.append((b["child_id"], R.hnf([tuple(v) for v in nodos[b["child_id"]]["M"]], beta)))
        for x in D:
            Hx = R.sumar(H, x, beta)
            if toca_F(Hx, F):
                continue
            assert k == "branch", f"nodo {i}: hoja-palabra con un d que no se poda"
            ok = [c for c, Hc in hijos if R.incluido(Hc, Hx)]
            assert ok, f"nodo {i}: d={x} sin hijo que lo cubra"
            dep[i].append(ok[0])
            cola.append(ok[0])
    # aciclicidad
    estado = {}

    def dfs(u):
        estado[u] = 1
        for v in dep.get(u, []):
            if estado.get(v) == 1:
                raise AssertionError("dependencias circulares")
            if v not in estado:
                dfs(v)
        estado[u] = 2
    sys.setrecursionlimit(10000)
    dfs(raiz)
    return g["name"], stats


if __name__ == "__main__":
    rutas = sys.argv[1:] or sorted(glob.glob(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                                                         "data", "cert_Y_*.json")))
    for r in rutas:
        nombre, st = verificar(r)
        print(f"OK  {os.path.basename(r):<32} {nombre:<9} nodos usados: simp={st['simplicity']} hoja={st['word_leaf']} "
              f"rama={st['branch']} rango_completo={st['full_rank']} (superreticulos revisados por fuerza bruta: "
              f"{st['superreticulos']}); ciclo mas largo usado: {st['max_largo']}")
