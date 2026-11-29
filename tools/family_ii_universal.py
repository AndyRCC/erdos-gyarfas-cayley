"""
family_ii_universal.py — Family (ii) of block B in the universal group G(s, t, c), an extension of Z^2 = <x, y> by
B = (Z_n)^k (split and non-split cases).
"""
import itertools
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block_b as BB  # noqa: E402


def mmul(A, B, n):
    k = len(A)
    return tuple(tuple(sum(A[i][l] * B[l][j] for l in range(k)) % n for j in range(k)) for i in range(k))


def mvec(A, v, n):
    return tuple(sum(A[i][j] * v[j] for j in range(len(v))) % n for i in range(len(v)))


def orden(A, n):
    k = len(A)
    I = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    P, e = A, 1
    while P != I:
        P, e = mmul(P, A, n), e + 1
    return e


class Universal:
    def __init__(self, n, s, t, c):
        self.n, self.k, self.c = n, len(c), tuple(c)
        self.os, self.ot = orden(s, n), orden(t, n)
        self.sp = [None] * self.os
        P = tuple(tuple(int(i == j) for j in range(self.k)) for i in range(self.k))
        for i in range(self.os):
            self.sp[i] = P
            P = mmul(P, s, n)
        self.tp = [None] * self.ot
        P = tuple(tuple(int(i == j) for j in range(self.k)) for i in range(self.k))
        for i in range(self.ot):
            self.tp[i] = P
            P = mmul(P, t, n)
        self._mu = {}

    # acciones
    def S(self, e, v):
        return mvec(self.sp[e % self.os], v, self.n)

    def T_(self, e, v):
        return mvec(self.tp[e % self.ot], v, self.n)

    def add(self, *vs):
        return tuple(sum(c) % self.n for c in zip(*vs))

    def neg(self, v):
        return tuple((-a) % self.n for a in v)

    def mu(self, j, d):
        """y^j x^d = mu(j, d) x^d y^j, d = +-1."""
        if (j, d) in self._mu:
            return self._mu[(j, d)]
        z = (0,) * self.k
        m11 = self.neg(self.S(1, self.T_(1, self.c)))          # yx = (-Tc) xy
        if j == 0:
            r = z
        elif d == 1:
            m_1 = self.neg(self.T_(-1, m11))                    # y^-1 x = (-t^-1 mu(1,1)) x y^-1
            r = self.add(self.T_(1, self.mu(j - 1, 1)), m11) if j > 0 else \
                self.add(self.T_(-1, self.mu(j + 1, 1)), m_1)
        else:
            m1m = self.neg(self.S(-1, m11))                     # y x^-1 = (-s^-1 mu(1,1)) x^-1 y
            mmm = self.S(-1, self.T_(-1, m11))                  # y^-1 x^-1 = (T^-1 mu(1,1)) x^-1 y^-1
            r = self.add(self.T_(1, self.mu(j - 1, -1)), m1m) if j > 0 else \
                self.add(self.T_(-1, self.mu(j + 1, -1)), mmm)
        self._mu[(j, d)] = r
        return r

    # grupo: elementos (b, i, j) = b x^i y^j
    def e(self):
        return ((0,) * self.k, 0, 0)

    def por_x(self, g, d):
        b, i, j = g
        return (self.add(b, self.S(i, self.mu(j, d))), i + d, j)      # b x^i (mu x^d y^j)

    def por_y(self, g, d):
        b, i, j = g
        return (b, i, j + d)

    def por_b(self, g, w):
        b, i, j = g
        return (self.add(b, self.S(i, self.T_(j, w))), i, j)

    def mul(self, g, h):
        b2, i2, j2 = h
        r = self.por_b(g, b2)
        for _ in range(abs(i2)):
            r = self.por_x(r, 1 if i2 > 0 else -1)
        return (r[0], r[1], r[2] + j2)

    def inv(self, g):
        b, i, j = g
        r = (self.e()[0], 0, -j)
        for _ in range(abs(i)):
            r = self.por_x(r, -1 if i > 0 else 1)
        return self.por_b(r, self.neg(b))


def es_par(G, w1, w2):
    v1, f1 = BB.vertices(G, w1)
    v2, f2 = BB.vertices(G, w2)
    e = G.e()
    return (f1 == e and f2 == e and len(set(v1)) == len(v1) and len(set(v2)) == len(v2)
            and set(v1) & set(v2) == {e})


def autoprueba(G):
    x, y = (G.e()[0], 1, 0), (G.e()[0], 0, 1)
    X, Y = G.inv(x), G.inv(y)
    w = G.e()
    for L in (X, Y, x, y):
        w = G.mul(w, L)
    assert w == (G.c, 0, 0), "[x, y] != c"
    import random
    rng = random.Random(1)
    for _ in range(30):
        a, b, c = [(tuple(rng.randrange(G.n) for _ in range(G.k)), rng.randint(-3, 3), rng.randint(-3, 3))
                   for _ in range(3)]
        assert G.mul(G.mul(a, b), c) == G.mul(a, G.mul(b, c)), "no asociativo"
        assert G.mul(a, G.inv(a)) == G.e() == G.mul(G.inv(a), a)


def main():
    n = 4
    c = (1, 0)
    mats = [((a, b), (cc, d)) for a, b, cc, d in itertools.product(range(n), repeat=4) if (a * d - b * cc) % 2]
    stats = Counter()
    resuelve = Counter()
    quedan = []
    for s in mats:
        for t in mats:
            if mmul(s, t, n) != mmul(t, s, n):
                continue
            G = Universal(n, s, t, c)
            T = lambda v: G.S(1, G.T_(1, v))       # noqa: E731
            Tp = lambda v: G.S(1, G.T_(-1, v))     # noqa: E731
            dos = lambda v: tuple(2 * a % n for a in v)  # noqa: E731
            if dos(G.add(T(c), G.neg(c))) != (0, 0) or dos(G.add(Tp(c), G.neg(c))) != (0, 0):
                continue
            stats["familia (ii)"] += 1
            autoprueba(G)
            x, y = (G.e()[0], 1, 0), (G.e()[0], 0, 1)
            if BB.analizar(G, x, y)["real"]:
                stats["F+/F- ya dan figure-eight"] += 1
                continue
            stats["sin F+/F-"] += 1
            X, Y = G.inv(x), G.inv(y)
            C1, C2 = [X, Y, x, y], [y, x, Y, X]

            def inv(ls):
                return [G.inv(L) for L in reversed(ls)]
            Qpp, Qmm = [x, x, y, y, X, X, Y, Y], [X, X, Y, Y, x, x, y, y]
            Qpm, Qmp = [x, x, Y, Y, X, X, y, y], [X, X, y, y, x, x, Y, Y]
            Wp = C1 + C2 + inv(C1) + inv(C2)
            Wm = C1 + inv(C2) + inv(C1) + C2
            pruebas = [("(Q++,Q--)", lambda: es_par(G, Qpp, Qmm)),
                       ("(Q++^2,Q--^2)", lambda: es_par(G, Qpp * 2, Qmm * 2)),
                       ("(Q+-^2,Q-+^2)", lambda: es_par(G, Qpm * 2, Qmp * 2)),
                       ("W+ trasl.", lambda: BB.es_figure_eight(G, Wp)),
                       ("W- trasl.", lambda: BB.es_figure_eight(G, Wm))]
            ok = [nombre for nombre, f in pruebas if f()]
            for nombre in ok:
                resuelve[nombre] += 1
            resuelve["primera: " + (ok[0] if ok else "NINGUNA")] += 1
            if not ok:
                quedan.append((s, t))
    print(f"   GL(2, Z4), c = (1,0), grupo universal G(s,t,c) (escindido o no): {dict(stats)}")
    for k, v in sorted(resuelve.items()):
        print(f"      {k:<22} {v}")
    print(f"   sin ninguna figure-eight de la lista: {len(quedan)}")
    return quedan


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
