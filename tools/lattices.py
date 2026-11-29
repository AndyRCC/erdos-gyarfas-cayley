"""
lattices.py — Lattice algebra in Z^n (Hermite normal form) and the lattice model of abelian coverings of a
multigraph Y.
"""
from __future__ import annotations

from collections import deque


# ------------------------------------------------------------------ HNF
def hnf(vectores, n):
    """Forma normal de Hermite de las filas dadas (lista de tuplas de largo n).
    Algoritmo estandar: por columnas, Euclides entre las filas con entrada no nula."""
    pool = [list(v) for v in vectores if any(v)]
    res = []
    for col in range(n):
        while True:
            nz = [r for r in pool if r[col] != 0]
            if len(nz) <= 1:
                break
            nz.sort(key=lambda r: abs(r[col]))
            piv = nz[0]
            for r in nz[1:]:
                q = r[col] // piv[col]
                for k in range(n):
                    r[k] -= q * piv[k]
            pool = [r for r in pool if any(r)]
        nz = [r for r in pool if r[col] != 0]
        if nz:
            piv = nz[0]
            pool.remove(piv)
            if piv[col] < 0:
                piv = [-a for a in piv]
            res.append(piv)
    for i in range(len(res)):
        pc = next(c for c in range(n) if res[i][c] != 0)
        for j in range(i):
            q = res[j][pc] // res[i][pc]
            if q:
                res[j] = [a - q * b for a, b in zip(res[j], res[i])]
    return tuple(tuple(r) for r in res)


def pivotes(H):
    return [next(c for c, a in enumerate(r) if a) for r in H]


def reducir(H, v):
    """Representante canonico de v modulo el reticulo con HNF H."""
    v = list(v)
    for r in H:
        pc = next(c for c, a in enumerate(r) if a)
        q = v[pc] // r[pc]
        if q:
            v = [a - q * b for a, b in zip(v, r)]
    return tuple(v)


def contiene(H, v):
    return not any(reducir(H, v))


def sumar(H, v, n):
    return hnf(list(H) + [tuple(v)], n)


def incluido(H1, H2):
    """H1 <= H2 ?"""
    return all(contiene(H2, r) for r in H1)


def rango(H):
    return len(H)


def det(H):
    p = 1
    for r in H:
        p *= r[next(c for c, a in enumerate(r) if a)]
    return p


def superreticulos(H, n):
    """Todos los reticulos L con M <= L <= Z^n, para M de rango completo (HNF H).
    Se enumeran como subgrupos del grupo finito G = Z^n / M (representantes canonicos)."""
    assert rango(H) == n and pivotes(H) == list(range(n))
    elems = [()]
    for i in range(n):
        elems = [e + (k,) for e in elems for k in range(H[i][i])]
    elems = [reducir(H, e) for e in elems]
    cero = tuple([0] * n)

    def suma(a, b):
        return reducir(H, tuple(x + y for x, y in zip(a, b)))

    def agregar(K, g):                      # <K, g> = union de K + j*g (grupo abeliano)
        S = set(K)
        x = g
        while x not in K:
            S |= {suma(k, x) for k in K}
            x = suma(x, g)
        return frozenset(S)
    inicio = frozenset({cero})
    vistos = {inicio}
    cola = deque([inicio])
    while cola:
        K = cola.popleft()
        for g in elems:
            if g not in K:
                K2 = agregar(K, g)
                if K2 not in vistos:
                    vistos.add(K2)
                    cola.append(K2)
    for K in vistos:
        yield hnf(list(H) + [k for k in K if any(k)], n)


# ------------------------------------------------------------------ multigrafo y caminatas
class Multigrafo:
    def __init__(self, nombre, n, aristas):
        self.nombre, self.n, self.aristas = nombre, n, [tuple(e) for e in aristas]
        assert all(u != w for u, w in self.aristas), "sin lazos"
        # arbol generador por BFS
        inc = [[] for _ in range(n)]
        for i, (u, w) in enumerate(self.aristas):
            inc[u].append((i, w, +1))
            inc[w].append((i, u, -1))
        self.inc = inc
        arbol = set()
        visto = {0}
        cola = deque([0])
        while cola:
            v = cola.popleft()
            for i, w, _ in inc[v]:
                if w not in visto:
                    visto.add(w)
                    arbol.add(i)
                    cola.append(w)
        assert len(visto) == n, "conexo"
        co = [i for i in range(len(self.aristas)) if i not in arbol]
        self.beta = len(co)
        self.edge_vec = []
        for i in range(len(self.aristas)):
            v = [0] * self.beta
            if i in co:
                v[co.index(i)] = 1
            self.edge_vec.append(tuple(v))
        # conjunto prohibido por simplicidad: pares de aristas paralelas
        F = set()
        for i in range(len(self.aristas)):
            for j in range(i + 1, len(self.aristas)):
                ui, wi = self.aristas[i]
                uj, wj = self.aristas[j]
                if {ui, wi} == {uj, wj}:
                    s = 1 if (ui, wi) == (uj, wj) else -1
                    F.add(canon(tuple(a - s * b for a, b in zip(self.edge_vec[i], self.edge_vec[j]))))
        self.F = sorted(F)

    def recorrer(self, inicio, pasos):
        """Devuelve (vertices, homologias parciales) o None si los pasos no encadenan."""
        v = inicio
        h = [0] * self.beta
        vs, hs = [v], [tuple(h)]
        for e, s in pasos:
            u, w = self.aristas[e]
            if s == 1 and u == v:
                v = w
            elif s == -1 and w == v:
                v = u
            else:
                return None
            h = [a + s * b for a, b in zip(h, self.edge_vec[e])]
            vs.append(v)
            hs.append(tuple(h))
        return vs, hs


def canon(v):
    for a in v:
        if a > 0:
            return tuple(v)
        if a < 0:
            return tuple(-x for x in v)
    return tuple(v)


def analizar_caminata(Y, inicio, pasos):
    """(f, D) de una caminata cerrada ciclicamente sin retrocesos; None si no es valida o es degenerada."""
    r = Y.recorrer(inicio, pasos)
    if r is None or r[0][-1] != inicio:
        return None
    L = len(pasos)
    for k in range(L):
        e1, s1 = pasos[k]
        e2, s2 = pasos[(k + 1) % L]
        if e1 == e2 and s1 == -s2:
            return None                     # retroceso
    vs, hs = r
    f = hs[-1]
    D = set()
    for i in range(L):
        for j in range(i + 1, L):
            if vs[i] == vs[j]:
                d = tuple(a - b for a, b in zip(hs[j], hs[i]))
                if not any(d):
                    return None              # degenerada: repite vertice en todo cubrimiento
                D.add(canon(d))
    return f, frozenset(D)
