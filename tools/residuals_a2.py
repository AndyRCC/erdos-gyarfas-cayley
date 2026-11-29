"""
residuals_a2.py — Block A of Lemma S', subcase A2 (x = y mod K'): the prediction T2/T6/C4/D2 for d >= 5 and the finite
residuals (F5; the 2-adic family with d in {3, 4}).
"""
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symbolic_levels as S  # noqa: E402
from residuals_a1 import Ext, figure_eight_C4_C8, fijos  # noqa: E402


def condiciones():
    out = {}
    for nombre, c in (("T2", S.candidato_traslado("A2", "xxYXyyXY", 2)),
                      ("T6", S.candidato_traslado("A2", "xxYXyyXY", 6)),
                      ("C4", S.candidato_traslado("A2", "xYYx", 2)),
                      ("D2", S.candidato_par("A2", "xYxY", "XyXy")),
                      ("W+", S.candidato_traslado("A2", "xYXyyXYx", 4)),
                      ("W-", S.candidato_traslado("A2", "xYYxyXXy", 4))):
        out[nombre] = c
        print(f"      {nombre}: req {sorted(c['req'])}  proh {sorted(c['proh'], key=str)}  niveles {c['niveles']}")
    return out


def anula_factory(U, a, m):
    k = len(a)

    def anula(P):
        r, v = [0] * k, list(a)
        for c in P:
            r = [(ri + c * vi) % m for ri, vi in zip(r, v)]
            v = [sum(U[i][j] * v[j] for j in range(k)) % m for i in range(k)]
        return all(x == 0 for x in r)
    return anula


def prueba_prediccion(muestras=1500, semilla=2):
    """En grupos reales A0 . C_d (d >= 5), la regla T2/T6/C4/D2 predice una figure-eight y la hay."""
    import sympy
    cond = {n: c for n, c in condiciones().items() if n in ("T2", "T6", "C4", "D2")}
    rng = random.Random(semilla)
    st = Counter()
    hechos = 0
    while hechos < muestras:
        m = rng.choice([2, 3, 4, 5, 6, 7, 8, 9])
        k = rng.choice([1, 2])
        U = [[rng.randrange(m) for _ in range(k)] for _ in range(k)]
        if sympy.gcd(int(sympy.Matrix(U).det()) % m, m) != 1:
            continue
        a = tuple(rng.randrange(m) for _ in range(k))
        an = anula_factory(U, a, m)
        if an((1,)) or an((-1, 1)):
            continue
        # orden de u (para elegir d multiplo, d >= 5)
        o = 1
        P = [row[:] for row in U]
        I = [[int(i == j) for j in range(k)] for i in range(k)]
        while P != I:
            P = [[sum(P[i][t] * U[t][j] for t in range(k)) % m for j in range(k)] for i in range(k)]
            o += 1
        d = o * rng.choice([1, 2, 3])
        while d < 5:
            d += o
        G = Ext(m, U, d, (0,) * k)
        x = ((0,) * k, 1)
        y = G.mul(x, (a, 0))
        X, Y = G.inv(x), G.inv(y)
        let = {"x": x, "X": X, "y": y, "Y": Y}
        hechos += 1
        pred = [n for n, c in cond.items() if S.evaluar_en_modulo(c, an)]
        assert pred, ("ninguna de T2, T6, C4, D2", m, U, a, d)
        n = pred[0]
        e = G.e()

        def verts(w):
            g, vs = e, []
            for L in w:
                vs.append(g)
                g = G.mul(g, let[L])
            return vs, g
        if n in ("T2", "T6", "C4"):
            w, kk = {"T2": ("xxYXyyXY", 2), "T6": ("xxYXyyXY", 6), "C4": ("xYYx", 2)}[n]
            vs, fin = verts(w)
            vi = G.inv(vs[kk])
            ok = fin == e and len(set(vs)) == len(w) and {G.mul(vi, q) for q in vs} & set(vs) == {e}
        else:
            v1, f1 = verts("xYxY")
            v2, f2 = verts("XyXy")
            ok = f1 == f2 == e and len(set(v1)) == len(set(v2)) == 4 and set(v1) & set(v2) == {e}
        assert ok, ("la prediccion falla en el grupo", n, m, U, a, d)
        st[n] += 1
    print(f"   A2, d >= 5: {hechos} grupos reales A0 . C_d, la regla predice y la figure-eight existe: {dict(st)}")


class ModQ:
    """Modulo Z_m^k / J (J invariante por U), con representantes canonicos."""

    def __init__(self, m, U, J):
        self.m, self.U, self.k = m, U, len(U)
        self.J = list(J)
        self.rep = {}
        for v in itertools.product(range(m), repeat=self.k):
            self.rep[v] = min(tuple((p + q) % m for p, q in zip(v, j)) for j in self.J)


class ExtM:
    """K = A0 . C_d con A0 = ModQ, y^... aqui g = x: (b, i)(b', j) = (b + u^i b' + [i+j >= d] b0, i+j mod d)."""

    def __init__(self, M, d, b0):
        self.M, self.d = M, d
        self.b0 = M.rep[tuple(b0)]
        k, m = M.k, M.m
        P = [tuple(tuple(int(r == c) for c in range(k)) for r in range(k))]
        for _ in range(d):
            Q = P[-1]
            P.append(tuple(tuple(sum(Q[r][t] * M.U[t][c] for t in range(k)) % m for c in range(k)) for r in range(k)))
        self.P = P

    def act(self, i, v):
        M = self.P[i % self.d]
        k = self.M.k
        return self.M.rep[tuple(sum(M[r][c] * v[c] for c in range(k)) % self.M.m for r in range(k))]

    def mul(self, g, h):
        (b, i), (b2, j) = g, h
        s = [(p + q) % self.M.m for p, q in zip(b, self.act(i, b2))]
        if i + j >= self.d:
            s = [(p + q) % self.M.m for p, q in zip(s, self.b0)]
        return (self.M.rep[tuple(s)], (i + j) % self.d)

    def e(self):
        return ((0,) * self.M.k, 0)

    def inv(self, g):
        b, i = g
        j = (-i) % self.d
        c = [(p + (q if i > 0 else 0)) % self.M.m for p, q in zip(b, self.b0)]
        h = (self.act(j, tuple((-p) % self.M.m for p in c)), j)
        assert self.mul(g, h) == self.e()
        return h


def submodulos(m, U, base):
    """Todos los subgrupos U-invariantes que contienen a 'base' (BFS sobre uniones con submodulos ciclicos)."""
    k = len(U)
    elems = list(itertools.product(range(m), repeat=k))

    def cerrar(gens):
        S_ = {(0,) * k}
        cola = list(gens)
        while cola:
            v = cola.pop()
            if v in S_:
                continue
            nuevos = {tuple((p + q) % m for p, q in zip(v, w)) for w in S_}
            S_.add(v)
            uv = tuple(sum(U[i][j] * v[j] for j in range(k)) % m for i in range(k))
            cola.extend(nuevos | {uv})
        return frozenset(S_)
    inicio = cerrar(base)
    vistos, cola = {inicio}, [inicio]
    while cola:
        H = cola.pop()
        for g in elems:
            if g not in H:
                H2 = cerrar(list(H) + [g])
                if H2 not in vistos:
                    vistos.add(H2)
                    cola.append(H2)
    return vistos


def residuales_d34():
    """Familia 2-adica 4a = 2(u-1)a = 0 con u^d = 1, d en {3, 4}: todos los modulos ciclicos y todo b0."""
    st = Counter()
    for d in (3, 4):
        m, k = 4, d
        U = [[int(i == (j + 1) % d) for j in range(d)] for i in range(d)]          # u = shift ciclico
        a = tuple(int(i == 0) for i in range(d))
        ua = tuple(int(i == 1) for i in range(d))

        def u_pow(v, e):
            for _ in range(e % d):
                v = tuple(v[(i - 1) % d] for i in range(d))
            return v
        base = [tuple((2 * (p - q)) % 4 for p, q in zip(u_pow(ua, s), u_pow(a, s))) for s in range(d)]
        for J in submodulos(m, U, base):
            M = ModQ(m, U, J)
            r = M.rep
            a_ = r[a]
            if a_ == r[(0,) * k] or r[tuple(2 * c % 4 for c in a)] == r[(0,) * k]:
                continue                                   # a = 0 o 2a = 0 (lo cubre (D+^2, D-^2))
            if r[ua] == a_:
                continue                                   # u a = a: abeliano
            if r[tuple((p + q) % 4 for p, q in zip(ua, a))] == r[(0,) * k]:
                continue                                   # (u+1) a = 0: lo cubre la C4
            fx = {r[v] for v in itertools.product(range(m), repeat=k)
                  if r[tuple(v[(i - 1) % d] for i in range(d))] == r[v]}
            for b0 in sorted(fx):
                G = ExtM(M, d, b0)
                x = ((0,) * k, 1)
                y = G.mul(x, (a_, 0))
                S_ = [x, G.inv(x), y, G.inv(y)]
                if len(set(S_)) < 4:
                    continue
                res = figure_eight_C4_C8(G, S_)
                assert res, ("A2 d in {3,4}: sin figure-eight", d, sorted(J), b0)
                st[(f"d={d}", res)] += 1
    print(f"   A2, d en {{3, 4}}, familia 4a = 2(u-1)a = 0 (todos los modulos y b0): {dict(st)}")


def residual_F5():
    st = Counter()
    for u in (2, 3):
        for d in (4, 8, 12, 16):
            for b0 in fijos(5, [[u]], 1):
                G = Ext(5, [[u]], d, b0)
                x = ((0,), 1)
                y = G.mul(x, ((1,), 0))
                res = figure_eight_C4_C8(G, [x, G.inv(x), y, G.inv(y)])
                assert res
                st[(u, res)] += 1
    print(f"   A2 residual F5 (u = 2, 3; d = 4, 8, 12 y 16 > 14): {dict(st)}")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    prueba_prediccion()
    residual_F5()
    residuales_d34()
