"""
theorem_n_theta3.py — Theorem N: every Haar graph H(B, {0, u, v}) of a finite abelian group B (0, u, v distinct) has a cycle
whose length is a power of 2, i.e. every simple abelian covering of theta_3 does. Proof by words plus an
exhaustive check of the finitely many exceptional lattices, and a random cross-check.
"""
import os
import sys
import time
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vt_graphs as vt  # noqa: E402

VAL = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
EXCLUIDOS = {(1, 0), (0, 1), (1, -1)}     # direcciones primitivas que no pueden estar en L con m = 1


def canon(v):
    """Representante de {v, -v}: primera coordenada no nula positiva."""
    a, b = v
    if a < 0 or (a == 0 and b < 0):
        return (-a, -b)
    return v


def analizar(pal):
    """(f, D) o None si dos vertices son identicamente iguales."""
    x = (0, 0)
    lado0, lado1 = [x], []
    n = len(pal) // 2
    for l in range(n):
        a = VAL[pal[2 * l]]
        y = (x[0] + a[0], x[1] + a[1])
        lado1.append(y)
        b = VAL[pal[2 * l + 1]]
        x = (y[0] - b[0], y[1] - b[1])
        if l < n - 1:
            lado0.append(x)
    D = set()
    for lado in (lado0, lado1):
        for i in range(len(lado)):
            for j in range(i + 1, len(lado)):
                d = (lado[i][0] - lado[j][0], lado[i][1] - lado[j][1])
                if d == (0, 0):
                    return None
                D.add(canon(d))
    return x, frozenset(D)


def palabras(largo):
    pal = []

    def dfs():
        if len(pal) == largo:
            if pal[-1] != pal[0]:
                yield tuple(pal)
            return
        for s in (0, 1, 2):
            if not pal or s != pal[-1]:
                pal.append(s)
                yield from dfs()
                pal.pop()

    yield from dfs()


# ---------------------------------------------------------------- reticulos
class Reticulo:
    """L = <(a,0), (b,d)>, a, d > 0, 0 <= b < a (forma normal de Hermite). Indice a*d."""
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d):
        self.a, self.b, self.d = a, b, d

    def contiene(self, v):
        x, y = v
        if y % self.d:
            return False
        return (x - self.b * (y // self.d)) % self.a == 0


def todos_los_reticulos(N):
    for idx in range(1, N + 1):
        for a in range(1, idx + 1):
            if idx % a:
                continue
            d = idx // a
            for b in range(a):
                yield Reticulo(a, b, d)


class Virtual:
    """Reticulo virtual de rango 1: Z * m * z0."""
    __slots__ = ("z0", "m")

    def __init__(self, z0, m):
        self.z0, self.m = z0, m

    def contiene(self, v):
        x, y = v
        if (x, y) == (0, 0):
            return True
        a, b = self.z0
        if a * y - b * x != 0:
            return False
        j = x // a if a else y // b
        return j % self.m == 0


def valida(w, L):
    f, D = w[1], w[2]
    return L.contiene(f) and not any(L.contiene(d) for d in D)


def familias(V):
    """Pares (z0, m) relevantes para el caso (1)."""
    res = set()
    for v in V:
        if v == (0, 0):
            continue
        g = gcd(abs(v[0]), abs(v[1]))
        z0 = canon((v[0] // g, v[1] // g))
        for m in range(1, g + 1):
            if g % m == 0:
                res.add((z0, m))
    return res


def haar_menor_2k(L, Lmax=32):
    """Busqueda exhaustiva en H(Z^2/L, {0,u,v}) (vertice-transitivo)."""
    a, b, d = L.a, L.b, L.d

    def red(x, y):
        q, j = divmod(y, d)
        return ((x - b * q) % a, j)
    elems = [(x, j) for j in range(d) for x in range(a)]
    ix = {e: k for k, e in enumerate(elems)}
    n = len(elems)
    adj = [None] * (2 * n)
    for (x, j), k in ix.items():
        adj[k] = [n + ix[red(x + dx, j + dy)] for dx, dy in ((0, 0), (1, 0), (0, 1))]
    for (x, j), k in ix.items():
        adj[n + k] = [ix[red(x - dx, j - dy)] for dx, dy in ((0, 0), (1, 0), (0, 1))]
    cache = {}
    Lc = 4
    while Lc <= Lmax:
        if vt.ciclo_por_vertice(adj, 0, Lc, cache) is not None:
            return Lc
        Lc *= 2
    return None


def main():
    t0 = time.time()
    todas = []
    for largo in (4, 8, 16):
        for pal in palabras(largo):
            r = analizar(pal)
            if r is not None:
                todas.append((pal, r[0], r[1]))
    print(f"palabras no degeneradas de largo 4/8/16: {len(todas)}")
    porclave = {w[0]: w for w in todas}
    nom = {"a": 0, "b": 1, "c": 2}
    W = [porclave[tuple(nom[ch] for ch in s)] for s in ("abababcabacabcbc", "ababcacbcabcbcbc")]
    # cerradura voraz del caso (1)
    norma = lambda w: max([abs(c) for v in w[2] for c in v] + [abs(c) for c in w[1]])  # noqa: E731
    todas.sort(key=lambda w: (len(w[0]), norma(w)))
    while True:
        V = set()
        for w in W:
            V |= w[2]
            V.add(canon(w[1]))
        agregado = False
        sin_solucion = []
        for z0, m in sorted(familias(V)):
            if m == 1 and z0 in EXCLUIDOS:
                continue
            Lv = Virtual(z0, m)
            if any(valida(w, Lv) for w in W):
                continue
            cand = next((w for w in todas if valida(w, Lv)), None)
            if cand is None:
                sin_solucion.append((z0, m))
            else:
                W.append(cand)
                agregado = True
                break
        if not agregado:
            break
    print(f"palabras usadas |W| = {len(W)}; vectores |V| = {len(V)}; familias (z0,m) del caso (1): "
          f"{len(familias(V))}; sin palabra valida: {sin_solucion}")
    letras = "abc"
    for w in W:
        print(f"   {''.join(letras[s] for s in w[0]):<18} f={w[1]}")
    assert not sin_solucion, "hay familias del caso (1) sin palabra: hace falta otro argumento"
    # caso (2): reticulos de indice acotado
    Vl = sorted(V)
    Nstar = 0
    for i in range(len(Vl)):
        for j in range(i + 1, len(Vl)):
            dt = abs(Vl[i][0] * Vl[j][1] - Vl[i][1] * Vl[j][0])
            Nstar = max(Nstar, dt)
    print(f"caso (2): indice <= N* = {Nstar}")
    total = sin_pal = 0
    peor = 0
    for L in todos_los_reticulos(Nstar):
        if any(L.contiene(e) for e in EXCLUIDOS):
            continue
        total += 1
        if any(valida(w, L) for w in W):
            continue
        sin_pal += 1
        mm = haar_menor_2k(L)
        assert mm is not None, ("SIN ciclo <= 32", L.a, L.b, L.d)
        peor = max(peor, mm)
    print(f"   {total} reticulos de indice <= {Nstar} (con las restricciones): en {sin_pal} ninguna palabra de W "
          f"sirve y la busqueda exhaustiva encontro un ciclo 2^k (peor {peor})")
    print(f"TEOREMA N verificado: todo H(B,{{0,u,v}}) tiene un ciclo 2^k.   ({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    main()


def verificacion_cruzada(n_random=3000, semilla=11):
    """Chequeo independiente del mecanismo: (a) para reticulos aleatorios de indice > 9 alguna
    palabra de W es valida; (b) esa palabra da un ciclo SIMPLE real en Z^2/L (construido elemento por
    elemento, sin usar los conjuntos D); (c) para indice <= 400, la busqueda exhaustiva confirma."""
    import random
    rng = random.Random(semilla)
    nom = {"a": 0, "b": 1, "c": 2}
    W = []
    for s in ("abababcabacabcbc", "ababcacbcabcbcbc", "acac", "acbc", "bcbc", "abab", "abac", "abcb"):
        pal = tuple(nom[ch] for ch in s)
        f, D = analizar(pal)
        W.append((pal, f, D))
    probados = exhaustivos = 0
    while probados < n_random:
        idx = rng.randint(10, 5000)
        divs = [a for a in range(1, idx + 1) if idx % a == 0]
        a = rng.choice(divs)
        L = Reticulo(a, rng.randrange(a), idx // a)
        if any(L.contiene(e) for e in EXCLUIDOS):
            continue
        ok = [w for w in W if valida(w, L)]
        assert ok, ("ninguna palabra sirve con indice > 9", a, L.b, L.d)
        pal = ok[0][0]
        # (b) construir el ciclo en Z^2/L
        def red(x, y):
            q, j = divmod(y, L.d)
            return ((x - L.b * q) % L.a, j)
        x = (0, 0)
        verts = [(0, red(*x))]
        for k, s in enumerate(pal):
            dv = VAL[s]
            if k % 2 == 0:
                x = (x[0] + dv[0], x[1] + dv[1])
                lado = 1
            else:
                x = (x[0] - dv[0], x[1] - dv[1])
                lado = 0
            verts.append((lado, red(*x)))
        assert verts[-1] == verts[0] and len(set(verts[:-1])) == len(pal), ("la palabra no es ciclo real", a, L.b, L.d)
        if idx <= 400:
            m = haar_menor_2k(L, 16)
            assert m is not None and m <= len(pal)
            exhaustivos += 1
        probados += 1
    print(f"verificacion cruzada: {probados} reticulos aleatorios de indice 10..5000, siempre sirve una palabra "
          f"y es un ciclo simple real; {exhaustivos} confirmados ademas por busqueda exhaustiva")


if __name__ == "__main__" and "--cruzada" in sys.argv:
    verificacion_cruzada()
