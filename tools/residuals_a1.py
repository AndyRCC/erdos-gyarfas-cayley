"""
residuals_a1.py — Block A of Lemma S', subcase A1 (x in an abelian normal subgroup A0): the model K = A0 <y> with
y^d = b0, and the exhaustive check of the finite residual modules (every d, every b0).
"""
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


class Ext:
    """K = A0 . C_d: elementos (b, i), b en (Z_m)^k, i en Z_d, con y^d = b0 (u b0 = b0, u^d = 1).
    (b, i)(b', j) = (b + u^i b' + [i + j >= d] b0, i + j mod d)."""

    def __init__(self, m, U, d, b0):
        self.m, self.d, self.k = m, d, len(U)
        self.b0 = tuple(b0)
        P = [tuple(tuple(int(r == c) for c in range(self.k)) for r in range(self.k))]
        for _ in range(d):
            Q = P[-1]
            P.append(tuple(tuple(sum(Q[r][t] * U[t][c] for t in range(self.k)) % m for c in range(self.k))
                           for r in range(self.k)))
        assert P[d] == P[0], "u^d != 1"
        self.P = P
        assert self.act(1, self.b0) == self.b0, "b0 no es fijo por u"

    def act(self, i, v):
        M = self.P[i % self.d]
        return tuple(sum(M[r][c] * v[c] for c in range(self.k)) % self.m for r in range(self.k))

    def mul(self, g, h):
        (b, i), (b2, j) = g, h
        s = [(p + q) % self.m for p, q in zip(b, self.act(i, b2))]
        if i + j >= self.d:
            s = [(p + q) % self.m for p, q in zip(s, self.b0)]
        return (tuple(s), (i + j) % self.d)

    def e(self):
        return ((0,) * self.k, 0)

    def inv(self, g):
        b, i = g
        j = (-i) % self.d
        c = [(p + (q if i > 0 else 0)) % self.m for p, q in zip(b, self.b0)]
        bb = self.act(j, tuple((-p) % self.m for p in c))
        h = (bb, j)
        assert self.mul(g, h) == self.e()
        return h


def figure_eight_C4_C8(G, S):
    """Busca una figure-eight de dos C4 o dos C8 por e (traslado o pares). Devuelve (L, tipo) o None."""
    e = G.e()
    for L in (4, 8):
        ciclos = []
        camino = [e]

        def dfs(v, prof):
            for s in S:
                w = G.mul(v, s)
                if prof == L - 1:
                    if w == e:
                        ciclos.append(list(camino))
                    continue
                if w in camino:
                    continue
                camino.append(w)
                dfs(w, prof + 1)
                camino.pop()
        dfs(e, 0)
        for C in ciclos:
            V = set(C)
            for v in C[1:]:
                vi = G.inv(v)
                if {G.mul(vi, w) for w in C} & V == {e}:
                    return L, "traslado"
        conj = list({frozenset(C[1:]) for C in ciclos})
        for i in range(len(conj)):
            for j in range(i + 1, len(conj)):
                if not (conj[i] & conj[j]):
                    return L, "par"
    return None


def fijos(m, U, k):
    out = []
    for v in itertools.product(range(m), repeat=k):
        uv = tuple(sum(U[r][c] * v[c] for c in range(k)) % m for r in range(k))
        if uv == v:
            out.append(v)
    return out


def residuales_finitos():
    casos = []
    for u in (2, 3, 4, 5):
        casos.append((f"Z7, u={u}", 7, [[u]], (1,)))
    for u in (2, 3):
        casos.append((f"Z5, u={u}", 5, [[u]], (1,)))
    # Z4 (+) Z2 = <(1,0), (0,2)> en Z4^2, con U = [[1,1],[2,1]] (u^2 = -1 en ese submodulo)
    casos.append(("Z4+Z2, u^2=-1", 4, [[1, 1], [2, 1]], (1, 0)))
    # familia u^2 = 1 con ord(x) en {3, 4} (los cocientes ciclicos de Z_n[C2] con u != +-1 sobre a):
    casos.append(("F3^2, u=swap", 3, [[0, 1], [1, 0]], (1, 0)))
    casos.append(("Z4^2, u=swap", 4, [[0, 1], [1, 0]], (1, 0)))
    casos.append(("Z4^2/<(2,2)>, u=swap", 4, [[3, 0], [2, 1]], (1, 0)))   # = Z4 (+) Z2, e2 = a + z fijo
    res = Counter()
    for nombre, m, U, a in casos:
        k = len(U)
        # orden de u sobre el submodulo generado por a (= orden sobre la orbita de a)
        v, o = a, 0
        while True:
            v = tuple(sum(U[r][c] * v[c] for c in range(k)) % m for r in range(k))
            o += 1
            if v == a:
                break
        ds = [d for d in range(o, 15) if d % o == 0] + [o * (15 // o + 1)]
        for d in ds:
            try:
                Ext(m, U, d, (0,) * k)
            except AssertionError:
                continue               # u^d != 1 en todo Z_m^k: ese d no es posible con este modelo
            for b0 in fijos(m, U, k):
                G = Ext(m, U, d, b0)
                x = (tuple(a), 0)
                for w in itertools.product(range(m), repeat=k):
                    y = (tuple(w), 1 % d)
                    S = [x, G.inv(x), y, G.inv(y)]
                    if len(set(S)) < 4:
                        continue
                    r = figure_eight_C4_C8(G, S)
                    assert r, ("sin figure-eight", nombre, d, b0, w)
                    res[(nombre, "d<=14" if d <= 14 else "d=D>14", r)] += 1
    for kk, vv in sorted(res.items(), key=str):
        print(f"      {kk}: {vv}")
    print("   residuales finitos de A1.ii y de u^2 = 1 con ord(x) <= 4: todos con figure-eight de dos C4 o dos C8 (d <= 14 y d = D > 14)")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    residuales_finitos()
