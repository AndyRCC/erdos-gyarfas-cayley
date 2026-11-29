"""
vt_graphs.py — Tools for large vertex-transitive graphs: builds Cayley graphs by BFS on permutations (without a full
multiplication table) and searches cycles on generic adjacency lists; also works for coset graphs.
"""
from __future__ import annotations

from collections import defaultdict, deque


def mul(p, q):
    """Primero p, luego q (misma convencion que cayley_core)."""
    return tuple(q[x] for x in p)


def inversa(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def orden(p):
    e = tuple(range(len(p)))
    k, x = 1, p
    while x != e:
        x = mul(x, p)
        k += 1
    return k


class CayleyPerm:
    def __init__(self, gens):
        gens = [tuple(g) for g in gens]
        assert all(inversa(g) in gens for g in gens), "S debe ser simetrico"
        e = tuple(range(len(gens[0])))
        assert e not in gens
        self.gens = gens
        self.inv_letra = [gens.index(inversa(g)) for g in gens]
        self.elems = [e]
        self.idx = {e: 0}
        cola = deque([e])
        while cola:
            g = cola.popleft()
            for s in gens:
                h = mul(g, s)
                if h not in self.idx:
                    self.idx[h] = len(self.elems)
                    self.elems.append(h)
                    cola.append(h)
        self.n = len(self.elems)
        self.adj = [[self.idx[mul(g, s)] for s in gens] for g in self.elems]

    def palabra_de_ciclo(self, vertices):
        """Convierte una lista de vertices (ciclo cerrado implicito) en palabra de letras."""
        pal = []
        k = len(vertices)
        for i in range(k):
            v, w = vertices[i], vertices[(i + 1) % k]
            pal.append(self.adj[v].index(w))
        return pal


def verificar_palabra_perm(gens, palabra):
    """Ciclo simple por e de largo len(palabra), calculado multiplicando permutaciones."""
    e = tuple(range(len(gens[0])))
    g = e
    vistos = {e}
    for k, i in enumerate(palabra):
        g = mul(g, gens[i])
        if k < len(palabra) - 1:
            if g in vistos:
                return False
            vistos.add(g)
    return g == e and len(vistos) == len(palabra) and len(palabra) >= 3


def _caminos_gen(adj, v0, largo):
    """Genera caminos simples desde v0 de largo `largo` (tuplas de vertices)."""
    camino = [v0]
    en = {v0}

    def dfs(v, prof):
        if prof == largo:
            yield tuple(camino)
            return
        for w in adj[v]:
            if w in en:
                continue
            camino.append(w)
            en.add(w)
            yield from dfs(w, prof + 1)
            camino.pop()
            en.discard(w)

    yield from dfs(v0, 0)


def ciclo_por_vertice(adj, v0, L, _cache=None):
    """Ciclo simple de largo L >= 3 por v0 (lista de L vertices empezando en v0) o None.
    Exhaustivo: une un camino de largo h1 = L//2 con otro de largo h2 = L - h1 que terminan en
    el mismo vertice y tienen interiores disjuntos. Memoria ~ (numero de caminos de largo h1)."""
    assert L >= 3
    h1, h2 = L // 2, L - L // 2
    cache = _cache if _cache is not None else {}
    if h1 not in cache:
        A = defaultdict(list)
        for c in _caminos_gen(adj, v0, h1):
            A[c[-1]].append((frozenset(c[1:-1]), c))
        cache[h1] = A
    A = cache[h1]
    for c2 in _caminos_gen(adj, v0, h2):
        lista = A.get(c2[-1])
        if not lista:
            continue
        int2 = c2[1:-1]
        for int1, c1 in lista:
            if c1[1] != c2[1] and int1.isdisjoint(int2):
                return list(c1) + list(reversed(c2[1:-1]))
    return None


def dist_desde(adj, v0):
    d = [-1] * len(adj)
    d[v0] = 0
    cola = deque([v0])
    while cola:
        v = cola.popleft()
        for w in adj[v]:
            if d[w] < 0:
                d[w] = d[v] + 1
                cola.append(w)
    return d


def ciclo_dfs(adj, v0, L, limite_nodos=5_000_000, semilla=0):
    """Busca (NO exhaustivamente si se agota el limite) un ciclo de largo L por v0 con DFS y poda
    por distancias. Devuelve lista de vertices o None. Util para largos grandes."""
    import random
    rng = random.Random(semilla)
    d = dist_desde(adj, v0)
    camino = [v0]
    en = {v0}
    cont = [0]

    def dfs(v, prof):
        cont[0] += 1
        if cont[0] > limite_nodos:
            raise TimeoutError
        if prof == L - 1:
            return v0 in adj[v]
        vec = list(adj[v])
        rng.shuffle(vec)
        for w in vec:
            if w in en or d[w] > L - prof - 1:
                continue
            camino.append(w)
            en.add(w)
            if dfs(w, prof + 1):
                return True
            camino.pop()
            en.discard(w)
        return False

    try:
        return list(camino) if dfs(v0, 0) else None
    except TimeoutError:
        return None
