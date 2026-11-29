"""
block_b.py — Block B of Lemma S' in actual groups K = B x| (Z_N x Z_M): the two figure-eights of C4 of
Y = Cay(K/K', ...) and the cases where they fail.
"""
import random
import sys
from collections import Counter


def matmul(A, B, n):
    k = len(A)
    return tuple(tuple(sum(A[i][l] * B[l][j] for l in range(k)) % n for j in range(k)) for i in range(k))


def matvec(A, v, n):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) % n for i in range(len(v)))


def matpow(A, e, n):
    k = len(A)
    R = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    for _ in range(e):
        R = matmul(R, A, n)
    return R


class Grupo:
    def __init__(self, n, k, s, t, N, M):
        self.n, self.k, self.N, self.M = n, k, N, M
        self.sp = [matpow(s, a, n) for a in range(N)]
        self.tp = [matpow(t, b, n) for b in range(M)]

    def act(self, a, b, v):
        return matvec(self.sp[a % self.N], matvec(self.tp[b % self.M], v, self.n), self.n)

    def mul(self, g, h):
        (v, a, b), (w, c, d) = g, h
        aw = self.act(a, b, w)
        return (tuple((p + q) % self.n for p, q in zip(v, aw)), (a + c) % self.N, (b + d) % self.M)

    def inv(self, g):
        v, a, b = g
        ia, ib = (-a) % self.N, (-b) % self.M
        w = self.act(ia, ib, v)
        return (tuple((-p) % self.n for p in w), ia, ib)

    def e(self):
        return (tuple([0] * self.k), 0, 0)


def orden_ok(A, e_, n):
    k = len(A)
    I = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    return matpow(A, e_, n) == I


def unidades_matrices(n, k, rng, ordenes):
    """matriz invertible al azar con orden que divide a algun valor en 'ordenes'."""
    for _ in range(2000):
        A = tuple(tuple(rng.randrange(n) for _ in range(k)) for _ in range(k))
        for o in ordenes:
            if orden_ok(A, o, n):
                return A, o
    return None


def vertices(G, letras):
    g = G.e()
    vs = [g]
    for L in letras[:-1]:
        g = G.mul(g, L)
        vs.append(g)
    fin = G.mul(g, letras[-1])
    return vs, fin


def es_figure_eight(G, letras):
    vs, fin = vertices(G, letras)
    if fin != G.e() or len(set(vs)) != len(vs):
        return False
    Vs = set(vs)
    for v in vs[1:]:
        vi = G.inv(v)
        if Vs & {G.mul(vi, u) for u in vs} == {G.e()}:
            return True
    return False


def analizar(G, x, y):
    X, Y = G.inv(x), G.inv(y)
    def prod(ls):
        g = G.e()
        for L in ls:
            g = G.mul(g, L)
        return g
    def invw(ls):
        return [G.inv(L) for L in reversed(ls)]
    res = {"pred": False, "real": False}
    e = G.e()
    for C1, C2 in (([X, Y, x, y], [y, x, Y, X]), ([x, Y, X, y], [y, X, Y, x])):
        al, ga = prod(C1), prod(C2)          # elementos de B (cierran en K/K')
        if al[1:] != (0, 0) or ga[1:] != (0, 0):
            continue
        A = al[0]
        Gm = ga[0]
        n = G.n
        def z(v):
            return all(c % n == 0 for c in v)
        def comb(p, q):
            return tuple((p * a + q * b) % n for a, b in zip(A, Gm))
        # prediccion (regla del Teorema unilateral)
        r2 = (z(comb(1, -1)) or z(comb(1, 1))) and not z(comb(2, 0)) and not z(A)
        wp = all(not z(comb(p, q)) for p, q in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 0), (0, 2), (2, 2), (2, 1), (1, 2)))
        wm = all(not z(comb(p, q)) for p, q in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 0), (0, 2), (2, -2), (2, -1), (1, -2)))
        res["pred"] |= r2 or wp or wm
        # realidad
        cands = [C1 + invw(C2), C1 + C2, C1 + C2 + invw(C1) + invw(C2), C1 + invw(C2) + invw(C1) + C2]
        res["real"] |= any(es_figure_eight(G, w) for w in cands)
    return res


def main(muestras=1500, semilla=5):
    rng = random.Random(semilla)
    stats = Counter()
    fallos = Counter()
    hechos = 0
    while hechos < muestras:
        n = rng.choice([2, 3, 4, 5, 7, 8, 9])
        k = rng.choice([1, 1, 2])
        N, M = rng.choice([5, 6, 7, 8, 10]), rng.choice([5, 6, 7, 8, 10])
        ss = unidades_matrices(n, k, rng, [N])
        tt = unidades_matrices(n, k, rng, [M])
        if not ss or not tt:
            continue
        s, t = ss[0], tt[0]
        if matmul(s, t, n) != matmul(t, s, n):
            continue
        G = Grupo(n, k, s, t, N, M)
        x = (tuple(rng.randrange(n) for _ in range(k)), 1, 0)
        y = (tuple(rng.randrange(n) for _ in range(k)), 0, 1)
        X, Y = G.inv(x), G.inv(y)
        c = G.mul(G.mul(G.mul(X, Y), x), y)
        if c == G.e():
            continue                             # x, y conmutan: no es el Bloque B
        r = analizar(G, x, y)
        stats[(r["pred"], r["real"])] += 1
        assert not (r["pred"] and not r["real"]), ("la regla predice figure-eight y no la hay", n, k, s, t, N, M, x, y)
        if not r["real"]:
            v = c[0]
            dos = all((2 * a) % n == 0 for a in v)
            cuatro = all((4 * a) % n == 0 for a in v)
            cinco = all((5 * a) % n == 0 for a in v)
            fallos[("2c=0" if dos else ("4c=0" if cuatro else ("5c=0" if cinco else "OTRO")))] += 1
        hechos += 1
    print(f"   {muestras} grupos metabelianos no abelianos (B = Z_n^k, n en 2..9, k <= 2):")
    print(f"   (prediccion, figure-eight real): {dict(stats)}")
    print(f"   fallos de F+/F- por familia: {dict(fallos)}")


if __name__ == "__main__":
    main()
