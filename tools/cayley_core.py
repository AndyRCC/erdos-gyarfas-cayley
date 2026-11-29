"""
cayley_core.py — Core tools: finite groups as permutation/multiplication tables, Cayley graphs and searches for
cycles whose length is a power of 2. Standard library only.
"""

from __future__ import annotations

from collections import defaultdict
from typing import Callable, Hashable, Iterable, Sequence


# ---------------------------------------------------------------------------
# Grupos finitos dados por generadores y una multiplicacion
# ---------------------------------------------------------------------------

class Grupo:
    """Grupo finito generado por `generadores` con producto `mul` (asociativo)."""

    def __init__(self, generadores: Sequence[Hashable], mul: Callable, identidad: Hashable,
                 nombre: str = ""):
        self.nombre = nombre
        elems = [identidad]
        idx = {identidad: 0}
        frontera = [identidad]
        while frontera:
            nueva = []
            for g in frontera:
                for s in generadores:
                    h = mul(g, s)
                    if h not in idx:
                        idx[h] = len(elems)
                        elems.append(h)
                        nueva.append(h)
            frontera = nueva
        self.elems = elems
        self.idx = idx
        self.n = len(elems)
        # tabla[i][j] = indice de elems[i] * elems[j]
        self.tabla = [[idx[mul(g, h)] for h in elems] for g in elems]
        self.inv = [row.index(0) for row in self.tabla]
        self.orden = [self._orden(i) for i in range(self.n)]

    def _orden(self, i: int) -> int:
        k, x = 1, i
        while x != 0:
            x = self.tabla[x][i]
            k += 1
        return k

    def involuciones(self) -> list[int]:
        return [i for i in range(self.n) if self.orden[i] == 2]

    def conmutan(self, a: int, b: int) -> bool:
        return self.tabla[a][b] == self.tabla[b][a]

    def tamano_subgrupo(self, S: Iterable[int]) -> int:
        """|<S>| = tamano de la componente de e en Cay(G,S)."""
        S = list(S)
        vistos = {0}
        pila = [0]
        while pila:
            v = pila.pop()
            for s in S:
                w = self.tabla[v][s]
                if w not in vistos:
                    vistos.add(w)
                    pila.append(w)
        return len(vistos)


# ---------------------------------------------------------------------------
# Constructores de grupos concretos
# ---------------------------------------------------------------------------

def _perm_mul(p, q):
    """Producto de permutaciones: primero p, luego q."""
    return tuple(q[x] for x in p)


def grupo_permutaciones(generadores, nombre=""):
    n = len(generadores[0])
    return Grupo([tuple(g) for g in generadores], _perm_mul, tuple(range(n)), nombre)


def ciclo_perm(n, *ciclos):
    """Permutacion de {0..n-1} dada como producto de ciclos disjuntos."""
    p = list(range(n))
    for c in ciclos:
        for k in range(len(c)):
            p[c[k]] = c[(k + 1) % len(c)]
    return tuple(p)


def simetrico(n):
    return grupo_permutaciones([ciclo_perm(n, (0, 1)), ciclo_perm(n, tuple(range(n)))], f"S{n}")


def alternante(n):
    gens = [ciclo_perm(n, (0, 1, k)) for k in range(2, n)]
    return grupo_permutaciones(gens, f"A{n}")


def psl2(p):
    """PSL(2,p), p primo impar, actuando en la recta proyectiva {0..p-1, inf=p}."""
    inf = p
    t = tuple([(x + 1) % p for x in range(p)] + [inf])           # x -> x+1
    s = [0] * (p + 1)                                             # x -> -1/x
    s[0], s[inf] = inf, 0
    for x in range(1, p):
        s[x] = (-pow(x, -1, p)) % p
    return grupo_permutaciones([t, tuple(s)], f"PSL(2,{p})")


def agl1(p, g):
    """AGL(1,p) = Z_p x| Z_p^* : x -> x+1, x -> g*x (g raiz primitiva)."""
    a = tuple((x + 1) % p for x in range(p))
    m = tuple((g * x) % p for x in range(p))
    return grupo_permutaciones([a, m], f"AGL(1,{p})")


def producto_directo(G1_gens, n1, G2_gens, n2, nombre=""):
    """Producto directo de dos grupos de permutaciones (puntos disjuntos)."""
    def ext1(p):
        return tuple(list(p) + list(range(n1, n1 + n2)))

    def ext2(q):
        return tuple(list(range(n1)) + [n1 + x for x in q])
    gens = [ext1(p) for p in G1_gens] + [ext2(q) for q in G2_gens]
    return grupo_permutaciones(gens, nombre)


def _mat_mul_mod(p):
    def mul(A, B):
        a, b, c, d = A
        e, f, g, h = B
        return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)
    return mul


def sl2(p):
    return Grupo([(1, 1, 0, 1), (0, p - 1, 1, 0)], _mat_mul_mod(p), (1, 0, 0, 1), f"SL(2,{p})")


def gl2(p, r):
    """GL(2,p) generado por SL(2,p) y diag(r,1), r raiz primitiva mod p."""
    return Grupo([(1, 1, 0, 1), (0, p - 1, 1, 0), (r, 0, 0, 1)], _mat_mul_mod(p), (1, 0, 0, 1),
                 f"GL(2,{p})")


# ---------------------------------------------------------------------------
# Certificados
# ---------------------------------------------------------------------------

def es_potencia_de_2(L: int) -> bool:
    return L >= 4 and (L & (L - 1)) == 0


def verificar_certificado(G, S: Sequence[int], palabra: Sequence[int]) -> bool:
    """True sii `palabra` describe un ciclo simple de Cay(G,S) por e de largo potencia de 2.
    Comprueba tambien que S sea valido (simetrico, sin la identidad) y que cada letra este en S.
"""
    Sset = set(S)
    if 0 in Sset or any(G.inv[s] not in Sset for s in Sset):
        return False
    L = len(palabra)
    if not es_potencia_de_2(L) or any(s not in Sset for s in palabra):
        return False
    tabla = G.tabla
    v = 0
    vistos = {0}
    for k, s in enumerate(palabra):
        v = tabla[v][s]
        if k < L - 1:
            if v in vistos:
                return False
            vistos.add(v)
    return v == 0 and len(vistos) == L


# ---------------------------------------------------------------------------
# Busqueda exhaustiva de un ciclo de largo L por la identidad
# ---------------------------------------------------------------------------

def _caminos_simples(tabla, S, largo, limite=None):
    """Lista de (extremo, mascara_interior, palabra) de caminos simples desde 0."""
    res = []
    palabra = []

    def dfs(v, mask, prof):
        if limite is not None and len(res) > limite:
            raise MemoryError("demasiados caminos")
        if prof == largo:
            res.append((v, mask & ~1 & ~(1 << v), tuple(palabra)))
            return
        for s in S:
            w = tabla[v][s]
            if (mask >> w) & 1:
                continue
            palabra.append(s)
            dfs(w, mask | (1 << w), prof + 1)
            palabra.pop()

    dfs(0, 1, 0)
    return res


def buscar_ciclo(G: Grupo, S: Sequence[int], L: int, limite_caminos=None):
    """Devuelve un certificado (palabra) de un ciclo de largo L por e, o None si no existe."""
    assert L >= 4 and L % 2 == 0
    mitad = L // 2
    caminos = _caminos_simples(G.tabla, S, mitad, limite_caminos)
    por_extremo = defaultdict(list)
    for v, m, w in caminos:
        por_extremo[v].append((m, w))
    for lista in por_extremo.values():
        for i in range(len(lista)):
            mi, wi = lista[i]
            for j in range(i + 1, len(lista)):
                mj, wj = lista[j]
                if mi & mj == 0:
                    return wi + tuple(G.inv[s] for s in reversed(wj))
    return None


def menor_ciclo_potencia_2(G: Grupo, S: Sequence[int], max_L=32, limite_caminos=2_000_000):
    """(L, certificado) para el menor L en {4,8,...,max_L} con ciclo; (None, None) si ninguno.
    Si la busqueda de algun L se aborta por tamano, devuelve ('?L', None)."""
    L = 4
    while L <= max_L:
        try:
            cert = buscar_ciclo(G, S, L, limite_caminos)
        except MemoryError:
            return (f"?{L}", None)
        if cert is not None:
            assert verificar_certificado(G, S, cert), "certificado invalido (bug)"
            return (L, cert)
        L *= 2
    return (None, None)


# ---------------------------------------------------------------------------
# Lema A (certificados "faciles"): ver proofs/01_metabelian.md, Lema A
# ---------------------------------------------------------------------------

def certificado_facil(G: Grupo, S: Sequence[int]):
    """Intenta el Lema A. Devuelve (L, palabra, razon) o None.
    (A1) s en S con ord(s) = 2^k >= 4                      -> ciclo de largo ord(s)
    (A2) s,t en S, t no en {s, s^-1}, st = ts              -> ciclo de largo 4
    (A3) s,t en S, t no en {s, s^-1}, no conmutan, ord(st)=2^k -> ciclo de largo 2*ord(st)
    """
    for s in S:
        o = G.orden[s]
        if es_potencia_de_2(o):
            return (o, (s,) * o, f"A1: ord({s})={o}")
    for s in S:
        for t in S:
            if t == s or t == G.inv[s]:
                continue
            if G.conmutan(s, t):
                return (4, (s, t, G.inv[s], G.inv[t]), f"A2: {s},{t} conmutan")
    for s in S:
        for t in S:
            if t == s or t == G.inv[s]:
                continue
            m = G.orden[G.tabla[s][t]]
            if es_potencia_de_2(2 * m):
                return (2 * m, (s, t) * m, f"A3: ord({s}*{t})={m}")
    return None


# ---------------------------------------------------------------------------
# Enumeracion de conjuntos generadores "minimos" (Lema B)
# ---------------------------------------------------------------------------

def conjuntos_minimos(G: Grupo):
    """Genera (tipo, S) para los tres tipos del Lema B:
    'III' = {a,b,c} tres involuciones;  'IT' = {x, x^-1, t};  'XX' = {x, x^-1, y, y^-1}."""
    I = G.involuciones()
    pares = sorted({min(x, G.inv[x]) for x in range(1, G.n) if G.orden[x] >= 3})
    for i in range(len(I)):
        for j in range(i + 1, len(I)):
            for k in range(j + 1, len(I)):
                yield ("III", (I[i], I[j], I[k]))
    for x in pares:
        for t in I:
            yield ("IT", (x, G.inv[x], t))
    for i in range(len(pares)):
        for j in range(i + 1, len(pares)):
            x, y = pares[i], pares[j]
            yield ("XX", (x, G.inv[x], y, G.inv[y]))
