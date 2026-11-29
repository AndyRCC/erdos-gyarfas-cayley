"""
block_b_families.py — Families (i), (ii), (iii) of block B tested in actual groups where the figure-eights F+ and F- fail.
"""
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block_b as BB  # noqa: E402


def prod(G, ls):
    g = G.e()
    for L in ls:
        g = G.mul(g, L)
    return g


def es_par(G, w1, w2):
    v1, f1 = BB.vertices(G, w1)
    v2, f2 = BB.vertices(G, w2)
    e = G.e()
    return (f1 == e and f2 == e and len(set(v1)) == len(v1) and len(set(v2)) == len(v2)
            and set(v1) & set(v2) == {e})


def submodulo(G, c):
    """K' = submodulo de B generado por c bajo s, t (y sus inversas) y la suma."""
    n = G.n
    gens = [G.sp[1 % G.N], G.tp[1 % G.M], G.sp[-1 % G.N], G.tp[-1 % G.M]]
    S = {tuple([0] * G.k), c}
    cola = [c]
    while cola:
        v = cola.pop()
        nuevos = [BB.matvec(A, v, n) for A in gens] + [tuple((a + b) % n for a, b in zip(v, w)) for w in list(S)]
        for w in nuevos:
            if w not in S:
                S.add(w)
                cola.append(w)
    return S


def familia(G, c, x, y):
    n = G.n
    v = c[0]
    dos = all((2 * a) % n == 0 for a in v)
    cuatro = all((4 * a) % n == 0 for a in v)
    cinco = all((5 * a) % n == 0 for a in v)
    return "i" if dos else ("ii" if cuatro else ("iii" if cinco else "OTRO"))


def analizar(G, x, y):
    X, Y = G.inv(x), G.inv(y)
    e = G.e()

    def inv(ls):
        return [G.inv(L) for L in reversed(ls)]
    C1, C2 = [X, Y, x, y], [y, x, Y, X]
    C1p, C2p = [x, Y, X, y], [y, X, Y, x]
    Qpp, Qmm = [x, x, y, y, X, X, Y, Y], [X, X, Y, Y, x, x, y, y]
    Qpm, Qmp = [x, x, Y, Y, X, X, y, y], [X, X, y, y, x, x, Y, Y]
    Wp = C1 + C2 + inv(C1) + inv(C2)
    Wm = C1 + inv(C2) + inv(C1) + C2
    pruebas = {
        "(C1^2,C2^2)": lambda: es_par(G, C1 * 2, C2 * 2),
        "(C1'^2,C2'^2)": lambda: es_par(G, C1p * 2, C2p * 2),
        "(Q++,Q--)": lambda: es_par(G, Qpp, Qmm),
        "Q++Q-- trasl.": lambda: BB.es_figure_eight(G, Qpp + Qmm),
        "(Q++^2,Q--^2)": lambda: es_par(G, Qpp * 2, Qmm * 2),
        "(Q+-^2,Q-+^2)": lambda: es_par(G, Qpm * 2, Qmp * 2),
        "W+ trasl.": lambda: BB.es_figure_eight(G, Wp),
        "W- trasl.": lambda: BB.es_figure_eight(G, Wm),
    }
    ok = [k for k, f in pruebas.items() if f()]
    # identidades de modulo
    c = prod(G, C1)[0]
    n = G.n
    s, t, si, ti = G.sp[1 % G.N], G.tp[1 % G.M], G.sp[-1 % G.N], G.tp[-1 % G.M]
    mv = lambda A, w: BB.matvec(A, w, n)  # noqa: E731
    suma = lambda a, b: tuple((p + q) % n for p, q in zip(a, b))  # noqa: E731
    neg = lambda a: tuple((-p) % n for p in a)  # noqa: E731
    u = suma(c, mv(ti, c))
    vmm = suma(u, mv(si, u))
    assert prod(G, Qmm) == (vmm, 0, 0), "v(Q--) != (1+s^-1)(1+t^-1)c"
    T2 = lambda w: mv(s, mv(s, mv(t, mv(t, w))))  # noqa: E731
    assert prod(G, Qpp) == (T2(vmm), 0, 0), "v(Q++) != T^2 v(Q--)"
    assert prod(G, Qpm) == (neg(mv(s, mv(s, vmm))), 0, 0), "v(Q+-) != -s^2 v(Q--)"
    assert prod(G, Qmp) == (neg(mv(t, mv(t, vmm))), 0, 0), "v(Q-+) != -t^2 v(Q--)"
    # se sumerge Q++ U Q-- en Y = Cay(K/K')?
    Kp = submodulo(G, c)
    vs1, _ = BB.vertices(G, Qpp)
    vs2, _ = BB.vertices(G, Qmm)
    todos = vs1 + vs2[1:]

    def clase(g):        # g = (b, a, bb): representante mod K' = (b mod K', a, bb)
        return (min(tuple((p - q) % n for p, q in zip(g[0], kk)) for kk in Kp), g[1], g[2])
    sumerge = len({clase(g) for g in todos}) == len(todos)
    return ok, sumerge


def main(muestras=1500, semilla=17):
    rng = random.Random(semilla)
    por_fam = Counter()
    resueltos = Counter()
    por_prueba = Counter()
    quedan = Counter()
    hechos = 0
    while hechos < muestras:
        n = rng.choice([2, 3, 4, 5, 7, 8, 9])
        k = rng.choice([1, 1, 2])
        N, M = rng.choice([5, 6, 7, 8, 10]), rng.choice([5, 6, 7, 8, 10])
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
        c = G.mul(G.mul(G.mul(X, Y), x), y)
        if c == G.e():
            continue
        hechos += 1
        r = BB.analizar(G, x, y)
        if r["real"]:
            continue
        fam = familia(G, c, x, y)
        por_fam[fam] += 1
        ok, sumerge = analizar(G, x, y)
        for p in ok:
            por_prueba[(fam, p)] += 1
        if ok:
            resueltos[fam] += 1
        else:
            quedan[(fam, "Q sumergidos en Y" if sumerge else "Q colapsan en Y")] += 1
    print(f"   {muestras} metabelianos no abelianos (semilla {semilla}); fallos de F+/F- por familia: {dict(por_fam)}")
    print(f"   resueltos por alguna configuracion nueva: {dict(resueltos)}")
    for (fam, p), v in sorted(por_prueba.items()):
        print(f"      familia {fam:>3}  {p:<16} {v}")
    print(f"   SIN figure-eight en esta lista: {dict(quedan) if quedan else 0}")
    print("   identidades v(Q--) = (1+s^-1)(1+t^-1)c, v(Q++) = T^2 v(Q--), v(Q+-) = -s^2 v(Q--), "
          "v(Q-+) = -t^2 v(Q--): OK en todos")
    return quedan


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
