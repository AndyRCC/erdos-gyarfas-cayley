"""
sweep_a1v.py — Independent sweep of the subcases of A1.v (u^2 = 1, d in {2, 4}) and of family (ii) of block B in the
universal group G(s, t, c).
"""
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block_b as BB  # noqa: E402
import family_ii_universal as U  # noqa: E402
from residuals_a1 import figure_eight_C4_C8  # noqa: E402
from residuals_a2 import ExtM, ModQ  # noqa: E402


def es_par(G, w1, w2):
    v1, f1 = BB.vertices(G, w1)
    v2, f2 = BB.vertices(G, w2)
    e = G.e()
    return (f1 == e and f2 == e and len(set(v1)) == len(v1) and len(set(v2)) == len(v2)
            and set(v1) & set(v2) == {e})


def involuciones_conmutantes(n, k, rng, intentos=4000):
    """Pares (s, t) en GL(k, Z_n) con s^2 = t^2 = I y st = ts (la familia residual)."""
    I = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    invs = []
    for _ in range(intentos):
        A = tuple(tuple(rng.randrange(n) for _ in range(k)) for _ in range(k))
        if U.mmul(A, A, n) == I:
            invs.append(A)
    invs = list(set(invs)) + [I]
    return [(a, b) for a in invs for b in invs if U.mmul(a, b, n) == U.mmul(b, a, n)]


def familia_ii_residual(k=3, muestras=300, semilla=13):
    """Familia (ii) con s^2 = t^2 = I (asi T^2 v = v y s^2 v = t^2 v): debe resolverla (S++4, S--4) si v != 0."""
    rng = random.Random(semilla)
    n = 4
    pares = involuciones_conmutantes(n, k, rng)
    stats = Counter()
    hechos = 0
    for _ in range(40000):
        if hechos >= muestras:
            break
        s, t = rng.choice(pares)
        c = tuple(rng.randrange(n) for _ in range(k))
        if all(2 * a % n == 0 for a in c):
            continue
        G = U.Universal(n, s, t, c)
        cero = (0,) * k
        T = lambda v: G.S(1, G.T_(1, v))       # noqa: E731
        Tp = lambda v: G.S(1, G.T_(-1, v))     # noqa: E731
        dos = lambda v: tuple(2 * a % n for a in v)  # noqa: E731
        if dos(G.add(T(c), G.neg(c))) != cero or dos(G.add(Tp(c), G.neg(c))) != cero:
            continue
        x, y = (cero, 1, 0), (cero, 0, 1)
        if BB.analizar(G, x, y)["real"]:
            stats["F+/F- ya sirven"] += 1
            continue
        hechos += 1
        X, Y = G.inv(x), G.inv(y)
        Qpp, Qmm = [x, x, y, y, X, X, Y, Y], [X, X, Y, Y, x, x, y, y]
        S4pp = [x] * 4 + [y] * 4 + [X] * 4 + [Y] * 4
        S4mm = [X] * 4 + [Y] * 4 + [x] * 4 + [y] * 4
        g = G.e()
        for L in Qmm:
            g = G.mul(g, L)
        if g[0] == cero:
            ok, caso = es_par(G, Qpp, Qmm), "v = 0: (Q++,Q--)"
        else:
            ok, caso = es_par(G, S4pp, S4mm), "v != 0 (residual): (S++4,S--4)"
        assert ok, ("falla", s, t, c, caso)
        stats[caso] += 1
    print(f"   familia (ii) con s^2 = t^2 = I, B = Z4^{k}: {hechos} casos sin F+/F-: {dict(stats)}")


def familia_ii_rango3(muestras=300, semilla=11):
    rng = random.Random(semilla)
    n, k = 4, 3
    I = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    stats = Counter()
    hechos = intentos = 0
    while hechos < muestras and intentos < 200000:
        intentos += 1
        s = tuple(tuple(rng.randrange(n) for _ in range(k)) for _ in range(k))
        if not U.mmul(s, s, n) or rng.random() < 0:
            continue
        # t = polinomio en s (asi conmutan); se exige que s y t sean invertibles
        a0, a1, a2 = rng.randrange(n), rng.randrange(n), rng.randrange(n)
        s2 = U.mmul(s, s, n)
        t = tuple(tuple((a0 * I[i][j] + a1 * s[i][j] + a2 * s2[i][j]) % n for j in range(k)) for i in range(k))
        if not _invertible(s, n) or not _invertible(t, n):
            continue                     # (antes de U.orden: con s singular, U.orden no termina)
        c = tuple(rng.randrange(n) for _ in range(k))
        if all(2 * a % n == 0 for a in c):
            continue
        G = U.Universal(n, s, t, c)
        T = lambda v: G.S(1, G.T_(1, v))       # noqa: E731
        Tp = lambda v: G.S(1, G.T_(-1, v))     # noqa: E731
        dos = lambda v: tuple(2 * a % n for a in v)  # noqa: E731
        cero = (0,) * k
        if dos(G.add(T(c), G.neg(c))) != cero or dos(G.add(Tp(c), G.neg(c))) != cero:
            continue
        x, y = (cero, 1, 0), (cero, 0, 1)
        if BB.analizar(G, x, y)["real"]:
            stats["F+/F- ya sirven"] += 1
            continue
        hechos += 1
        X, Y = G.inv(x), G.inv(y)
        Qpp, Qmm = [x, x, y, y, X, X, Y, Y], [X, X, Y, Y, x, x, y, y]
        Qpm, Qmp = [x, x, Y, Y, X, X, y, y], [X, X, y, y, x, x, Y, Y]
        S4pp = [x] * 4 + [y] * 4 + [X] * 4 + [Y] * 4
        S4mm = [X] * 4 + [Y] * 4 + [x] * 4 + [y] * 4
        g = G.e()
        for L in Qmm:
            g = G.mul(g, L)
        v = g[0]
        T2v = G.S(2, G.T_(2, v))
        s2v, t2v = G.S(2, v), G.T_(2, v)
        if v == cero:
            caso, ok = "v = 0: (Q++,Q--)", es_par(G, Qpp, Qmm)
        elif T2v != v:
            caso, ok = "T^2v != v: (Q++^2,Q--^2)", es_par(G, Qpp * 2, Qmm * 2)
        elif s2v != t2v:
            caso, ok = "s^2v != t^2v: (Q+-^2,Q-+^2)", es_par(G, Qpm * 2, Qmp * 2)
        else:
            caso, ok = "resto: (S++4,S--4)", es_par(G, S4pp, S4mm)
        assert ok, ("la prediccion falla", s, t, c, caso)
        stats[caso] += 1
    print(f"   familia (ii), grupo universal con B = Z4^3: {hechos} casos sin F+/F-, todos resueltos por la cadena:")
    for kk, vv in sorted(stats.items()):
        print(f"      {kk:<32} {vv}")
    return stats


def _invertible(A, n):
    (a, b, c), (d, e, f), (g, h, i) = A
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    return det % 2 == 1                  # n = 4: invertible <=> det impar


class ExtQ:
    """K = A0 . C_d con A0 = Z_m^2 / J (J invariante por U), y^d = b0, en representantes canonicos."""

    def __init__(self, m, U, J, d, b0):
        self.m, self.U, self.d = m, U, d
        self.J = J
        self.rep = {}
        for v in itertools.product(range(m), repeat=2):
            self.rep[v] = min(tuple((v[0] + j[0]) % m, ) + ((v[1] + j[1]) % m,) for j in J)
        self.b0 = self.rep[tuple(b0)]
        self.Up = [((1, 0), (0, 1))]
        for _ in range(d):
            P = self.Up[-1]
            self.Up.append(tuple(tuple(sum(P[r][t] * U[t][c] for t in range(2)) % m for c in range(2)) for r in range(2)))

    def act(self, i, v):
        M = self.Up[i % self.d]
        return self.rep[tuple(sum(M[r][c] * v[c] for c in range(2)) % self.m for r in range(2))]

    def mul(self, g, h):
        (b, i), (b2, j) = g, h
        s = [(p + q) % self.m for p, q in zip(b, self.act(i, b2))]
        if i + j >= self.d:
            s = [(p + q) % self.m for p, q in zip(s, self.b0)]
        return (self.rep[tuple(s)], (i + j) % self.d)

    def e(self):
        return ((0, 0), 0)

    def inv(self, g):
        b, i = g
        j = (-i) % self.d
        c = [(p + (q if i > 0 else 0)) % self.m for p, q in zip(b, self.b0)]
        h = (self.act(j, tuple((-p) % self.m for p in c)), j)
        assert self.mul(g, h) == self.e()
        return h


def subgrupos_swap(m):
    """Subgrupos de Z_m^2 invariantes por el swap (generados por <= 2 vectores)."""
    vecs = list(itertools.product(range(m), repeat=2))

    def gen(gs):
        S = {(0, 0)}
        cola = [(0, 0)]
        while cola:
            v = cola.pop()
            for g in gs:
                w = ((v[0] + g[0]) % m, (v[1] + g[1]) % m)
                if w not in S:
                    S.add(w)
                    cola.append(w)
        return frozenset(S)
    out = set()
    for g1 in vecs:
        for g2 in vecs:
            if g2 < g1:
                continue
            H = gen([g1, g2])
            if all((b, a) in H for a, b in H):
                out.add(H)
    return out


def barrido_A1v(mmax=12, mmin=5):
    U2 = ((0, 1), (1, 0))
    stats = Counter()
    palabra_otra = Counter()
    modulos = 0
    for m in range(mmin, mmax + 1):
        for J in subgrupos_swap(m):
            Jl = list(J)
            rep = lambda v: min(((v[0] + j[0]) % m, (v[1] + j[1]) % m) for j in Jl)  # noqa: E731
            a = rep((1, 0))
            # orden de a en A0 y condiciones u != +-1
            o = next(t for t in range(1, m + 1) if rep((t % m, 0)) == (0, 0))
            if o < 5 or o != m:
                continue                         # ord(a) >= 5; o = m evita repetir modulos de m menor
            z = rep((0, 1))
            if z == a or z == rep(((-1) % m, 0)):
                continue
            modulos += 1
            fijos = {rep(v) for v in itertools.product(range(m), repeat=2) if rep((v[1], v[0])) == rep(v)}
            for d in (2, 4):
                for b0 in sorted(fijos):
                    G = ExtM(ModQ(m, U2, Jl), d, b0)
                    x, y = ((1, 0) and a, 0), ((0, 0), 1)
                    x = (a, 0)
                    S = [x, G.inv(x), y, G.inv(y)]
                    if len(set(S)) < 4 or G.mul(y, y) == G.e():
                        continue
                    r = figure_eight_C4_C8(G, S)
                    assert r, ("A1.v sin figure-eight", m, sorted(J), d, b0)
                    stats[(f"d={d}", r)] += 1
                    dos_az = rep(((2 * (1 + 0)) % m, (2 * (0 + 1)) % m)) == (0, 0)   # 2(a + z) = 0
                    if d == 4 and b0 == (0, 0) and dos_az:
                        X, Y = G.inv(x), G.inv(y)
                        w = [x, x, y, x, y, y, x, y]
                        vs, fin = BB.vertices(G, w)
                        okw = fin == G.e() and len(set(vs)) == 8 and \
                            set(vs) & {G.mul(G.inv(vs[2]), u) for u in vs} == {G.e()}
                        palabra_otra["xxyxyyxy paso 2 (d=4, b0=0, 2(a+z)=0): " + ("figure-eight" if okw else "NO")] += 1
    print(f"   A1.v: {modulos} modulos ciclicos A0 = Z_m^2/J (m <= {mmax}, u = swap, ord(a) = m >= 5), "
          f"d en {{2, 4}}, todo b0 fijo:")
    for kk, vv in sorted(stats.items(), key=str):
        print(f"      {kk}: {vv}")
    print(f"      otra palabra: {dict(palabra_otra)}")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    familia_ii_rango3()
    barrido_A1v()


def unilateral(muestras=1500, semilla=31):
    """Teorema S'-B-Unilateral en MI generador (block_b): si F+ se sumerge en
    Y = Cay(K/K'), las 5 figure-eights de F+ sola (C1^2|C2^2, C1C2, C1C2^-1, W+, W-) existen salvo en
    (i+) 2c = 0, Tc = c;  (ii+) 4c = 0, 2c != 0, 2(T-1)c = 0;  (iii+) 5c = 0, Tc = +-2c."""
    import block_b_families as BF
    rng = random.Random(semilla)
    st = Counter()
    hechos = 0
    while hechos < muestras:
        n = rng.choice([2, 3, 4, 5, 7, 8, 9])
        k = rng.choice([1, 1, 2])
        N, M = rng.choice([5, 6, 7, 8, 10, 12]), rng.choice([5, 6, 7, 8, 10, 12])
        ss = BB.unidades_matrices(n, k, rng, [N])
        tt = BB.unidades_matrices(n, k, rng, [M])
        if not ss or not tt:
            continue
        s, t = ss[0], tt[0]
        if BB.matmul(s, t, n) != BB.matmul(t, s, n):
            continue
        G = BB.Grupo(n, k, s, t, N, M)
        x = (tuple(rng.randrange(n) for _ in range(k)), 1, 0)
        y = (tuple(rng.randrange(n) for _ in range(k)), 0, 1)
        X, Y = G.inv(x), G.inv(y)
        C1, C2 = [X, Y, x, y], [y, x, Y, X]
        c = BB.vertices(G, C1)[1]
        if c == G.e():
            continue
        Kp = BF.submodulo(G, c[0])

        def clase(g):
            return (min(tuple((a - b) % n for a, b in zip(g[0], kk)) for kk in Kp), g[1], g[2])
        if len({clase(g) for g in (G.e(), x, X, y, Y)}) != 5:
            continue
        v1, _ = BB.vertices(G, C1)
        v2, _ = BB.vertices(G, C2)
        if len({clase(g) for g in v1 + v2[1:]}) != 7:
            continue                              # F+ no se sumerge en Y
        hechos += 1
        inv = lambda ls: [G.inv(L) for L in reversed(ls)]  # noqa: E731
        ok = (es_par(G, C1 * 2, C2 * 2) or BB.es_figure_eight(G, C1 + C2) or BB.es_figure_eight(G, C1 + inv(C2))
              or BB.es_figure_eight(G, C1 + C2 + inv(C1) + inv(C2)) or BB.es_figure_eight(G, C1 + inv(C2) + inv(C1) + C2))
        cv = c[0]
        Tc = G.act(1, 1, cv)
        z = lambda v: all(a % n == 0 for a in v)  # noqa: E731
        lin = lambda p, q: tuple((p * a + q * b) % n for a, b in zip(cv, Tc))  # noqa: E731
        fam = ("(i+)" if z(lin(2, 0)) and z(lin(1, -1)) else
               "(ii+)" if z(lin(4, 0)) and not z(lin(2, 0)) and z(lin(-2, 2)) else
               "(iii+)" if z(lin(5, 0)) and (z(lin(2, -1)) or z(lin(2, 1))) else "fuera")
        if not ok:
            assert fam != "fuera", ("fallo fuera de las tres familias", n, k, s, t, N, M, x, y)
            st["sin f8 de F+: " + fam] += 1
        else:
            st["con f8 de F+"] += 1
    print(f"   S'-B-Unilateral (mi generador, {muestras} grupos con F+ sumergida en Y): {dict(st)}")
