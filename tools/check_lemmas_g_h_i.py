"""
check_lemmas_g_h_i.py — Independent checks of Lemmas G, H and I (and Theorem J): the certificates are built from the
statements and checked in many groups with abelian normal subgroups A, and Lemma I in actual coverings.
"""
import cmath
import os
import random
import sys
from collections import defaultdict
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cayley_core as eg  # noqa: E402


# ------------------------------------------------------------------ utilidades de grupos
def subgrupo(G, gens):
    D = {0}
    fr = [0]
    while fr:
        v = fr.pop()
        for s in gens:
            w = G.tabla[v][s]
            if w not in D:
                D.add(w)
                fr.append(w)
    return D


def es_normal_abeliano(G, A):
    return (all(G.tabla[G.tabla[G.inv[g]][a]][g] in A for g in range(G.n) for a in A)
            and all(G.conmutan(a, b) for a in A for b in A))


def casos_grupos():
    """(grupo, A) con A normal abeliano."""
    res = []
    for p, g in ((7, 3), (11, 2), (13, 2)):
        G = eg.agl1(p, g)
        res.append((G, subgrupo(G, [G.idx[tuple((z + 1) % p for z in range(p))]]), f"AGL(1,{p})/C{p}"))
    G = eg.simetrico(4)
    res.append((G, subgrupo(G, [G.idx[eg.ciclo_perm(4, (0, 1), (2, 3))], G.idx[eg.ciclo_perm(4, (0, 2), (1, 3))]]), "S4/V4"))
    G = eg.alternante(4)
    res.append((G, subgrupo(G, [G.idx[eg.ciclo_perm(4, (0, 1), (2, 3))], G.idx[eg.ciclo_perm(4, (0, 2), (1, 3))]]), "A4/V4"))
    G = eg.gl2(3, 2)
    res.append((G, subgrupo(G, [G.idx[(2, 0, 0, 2)]]), "GL(2,3)/Z"))
    G = eg.grupo_permutaciones([eg.ciclo_perm(6, (0, 1)), eg.ciclo_perm(6, (0, 1, 2)),
                                eg.ciclo_perm(6, (3, 4)), eg.ciclo_perm(6, (3, 4, 5))], "S3xS3")
    res.append((G, subgrupo(G, [G.idx[eg.ciclo_perm(6, (0, 1, 2))], G.idx[eg.ciclo_perm(6, (3, 4, 5))]]), "S3xS3/C3^2"))
    pts = [(i, j) for i in range(5) for j in range(5)]
    ix = {q: k for k, q in enumerate(pts)}
    t1 = tuple(ix[((i + 1) % 5, j)] for (i, j) in pts)
    t2 = tuple(ix[(i, (j + 1) % 5)] for (i, j) in pts)
    rot = tuple(ix[((-j) % 5, i)] for (i, j) in pts)          # orden 4, irreducible
    G = eg.grupo_permutaciones([t1, t2, rot], "C5^2:C4")
    res.append((G, subgrupo(G, [G.idx[t1], G.idx[t2]]), "C5^2:C4/C5^2"))
    for G, A, nom in res:
        assert es_normal_abeliano(G, A), nom
    return res


# ------------------------------------------------------------------ 1. Lemas G y H
def chequeo_G_H():
    print("== 1. Lemas G y H")
    for G, A, nom in casos_grupos():
        cG = defaultdict(int)
        cH = defaultdict(int)
        for tipo, S in eg.conjuntos_minimos(G):
            inv = G.inv
            T = G.tabla
            for x in S:
                if x not in A or G.orden[x] < 3:
                    continue
                for y in S:
                    if y in (x, inv[x]):
                        continue
                    if y in A:
                        pal, caso = (x, y, inv[x], inv[y]), "y en A"
                    else:
                        z = T[T[y][x]][inv[y]]
                        if z == x:
                            pal, caso = (x, y, inv[x], inv[y]), "z=x"
                        elif z == inv[x]:
                            pal, caso = (x, y, x, inv[y]), "z=x^-1 (C4)"
                        else:
                            pal, caso = (x, y, x, inv[y], inv[x], y, inv[x], inv[y]), "C8"
                    assert eg.verificar_certificado(G, S, pal), ("G falla", nom, S, x, y, caso)
                    cG[caso] += 1
            for s in S:
                for t in S:
                    if s in A or t in A or G.orden[s] < 3 or G.orden[t] < 3 or t in (s, inv[s]):
                        continue
                    a = T[inv[s]][t]
                    if a not in A:
                        continue
                    b = T[T[s][a]][inv[s]]
                    if b == a:
                        pal, caso = (s, t, inv[s], inv[t]), "b=a"
                    elif b == inv[a]:
                        pal, caso = (s, inv[t], inv[t], s), "b=a^-1 (C4)"
                    else:
                        pal, caso = (s, inv[t], inv[s], t, t, inv[s], inv[t], s), "C8"
                        if T[s][s] in A:
                            caso = "C8 con s^2 en A"
                    assert eg.verificar_certificado(G, S, pal), ("H falla", nom, S, s, t, caso)
                    cH[caso] += 1
        print(f"   {nom:<14} G: {dict(cG)}   H: {dict(cH)}")


# ------------------------------------------------------------------ 2. Lema I (esposas)
def ciclos4(nbr):
    res = set()
    for v in nbr:
        for a in nbr[v]:
            for b in nbr[a]:
                if b == v:
                    continue
                for c in nbr[b]:
                    if c in (v, a):
                        continue
                    if v in nbr[c]:
                        cyc = (v, a, b, c)
                        k = min(range(4), key=lambda i: cyc[i])
                        r = cyc[k:] + cyc[:k]
                        r = min(r, (r[0],) + tuple(reversed(r[1:])))
                        res.add(r)
    return list(res)


def rotar(c, v):
    k = c.index(v)
    return c[k:] + c[:k]


def caminos(nbr, u, w, L, prohibidos):
    out = []
    cam = [u]

    def dfs(v, prof):
        if prof == L:
            if v == w:
                out.append(tuple(cam))
            return
        for x in nbr[v]:
            if x in cam or (x in prohibidos and not (x == w and prof == L - 1)):
                continue
            cam.append(x)
            dfs(x, prof + 1)
            cam.pop()

    dfs(u, 0)
    return out


def chequeo_I(muestras=300, semilla=5):
    print("== 2. Lema I (esposas) en cubrimientos de grafos de Cayley")
    rng = random.Random(semilla)
    total = defaultdict(int)
    for G, A, nom in casos_grupos() + [(eg.agl1(29, 2), None, "AGL(1,29)/C29"), (eg.agl1(37, 2), None, "AGL(1,37)/C37")]:
        if A is None:
            p = int(nom.split(",")[1].split(")")[0])
            A = subgrupo(G, [G.idx[tuple((z + 1) % p for z in range(p))]])
        clase = {}
        k = 0
        for g in range(G.n):
            if g not in clase:
                for a in A:
                    clase[G.tabla[a][g]] = k
                k += 1
        conjuntos = [S for _, S in eg.conjuntos_minimos(G)
                     if len({clase[s] for s in S}) == len(S) and all(s not in A for s in S)]
        rng.shuffle(conjuntos)
        for S in conjuntos[:40]:
            rep = {}
            for g in range(G.n):
                rep.setdefault(clase[g], g)
            nbr = defaultdict(dict)
            for c, g in rep.items():
                for s in S:
                    nbr[c][clase[G.tabla[g][s]]] = s
            C4s = ciclos4(nbr)
            if len(C4s) < 2:
                continue
            for _ in range(muestras // 40):
                C1, C2 = rng.sample(C4s, 2)
                comun = set(C1) & set(C2)
                if len(comun) == 1:                       # m = 0: figure-eight
                    v = comun.pop()
                    m, B, v1, v2 = 0, (v,), v, v
                elif not comun:                            # m = 1: puente de largo 4
                    v1, v2 = rng.choice(C1), rng.choice(C2)
                    Bs = caminos(nbr, v1, v2, 4, set(C1) | set(C2))
                    if not Bs:
                        continue
                    m, B = 1, rng.choice(Bs)
                else:
                    continue
                c1 = rotar(C1, v1) + (v1,)
                c2 = rotar(C2, v2) + (v2,)

                def letras(seq):
                    return [nbr[seq[i]][seq[i + 1]] for i in range(len(seq) - 1)]
                L1, L2, LB = letras(c1), letras(c2), letras(B)
                L1i, L2i, LBi = letras(c1[::-1]), letras(c2[::-1]), letras(B[::-1])
                g0 = rep[v1]

                def fin(g, pal):
                    for s in pal:
                        g = G.tabla[g][s]
                    return g
                alfa = G.tabla[fin(g0, L1)][G.inv[g0]]      # voltaje izquierdo de C1
                h0 = fin(g0, LB)
                gama = G.tabla[fin(h0, L2)][G.inv[h0]]      # voltaje izquierdo de C2
                if alfa == 0:
                    pal, esperado, caso = L1, 4, "alfa=e"
                elif gama == 0:
                    pal, esperado, caso = L2, 4, "gama=e"      # C2 se levanta solo, desde h0
                elif alfa == gama:
                    pal, esperado, caso = L1 + LB + L2i + LBi, 2 ** (2 + m + 1), "alfa=gama"
                elif alfa == G.inv[gama]:
                    pal, esperado, caso = L1 + LB + L2 + LBi, 2 ** (2 + m + 1), "alfa=gama^-1"
                else:
                    pal = L1 + LB + L2 + LBi + L1i + LB + L2i + LBi
                    esperado, caso = 2 ** (2 + m + 2), "conmutador"
                inicio = h0 if caso == "gama=e" else g0
                # verificacion: ciclo simple desde 'inicio' con exactamente 'esperado' vertices
                v = inicio
                vis = [v]
                for s in pal:
                    v = G.tabla[v][s]
                    vis.append(v)
                assert len(pal) == esperado and vis[-1] == inicio and len(set(vis[:-1])) == esperado, \
                    ("Lema I FALLA", nom, S, m, caso)
                total[(m, caso)] += 1
    for k in sorted(total):
        print(f"   m={k[0]} caso {k[1]:<13}: {total[k]}")
    print(f"   total esposas probadas: {sum(total.values())}, fallas: 0")


# ------------------------------------------------------------------ 3. Teorema J: palabras
def primos_hasta(n):
    cr = bytearray([1]) * (n + 1)
    cr[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if cr[i]:
            cr[i * i::i] = bytearray(len(cr[i * i::i]))
    return [i for i in range(n + 1) if cr[i]]


def raices_orden(p, d):
    return [a for a in range(2, p) if pow(a, d, p) == 1 and all(pow(a, d // q, p) != 1 for q in primos_hasta(d) if d % q == 0)]


def mul_af(u, v, p):
    """(a1,b1)(a2,b2) = (a1 a2, a1 b2 + b1)."""
    return (u[0] * v[0] % p, (u[0] * v[1] + u[1]) % p)


def inv_af(u, p):
    ai = pow(u[0], -1, p)
    return (ai, (-ai * u[1]) % p)


def es_ciclo_af(palabra, letras, p):
    g = (1, 0)
    vis = [g]
    for ch in palabra:
        g = mul_af(g, letras[ch], p)
        vis.append(g)
    return vis[-1] == (1, 0) and len(set(vis[:-1])) == len(palabra)


PALABRAS_IT = {3: "xxtxxtxxtxxtXtXt", 5: "xxxtxtxtxxxtxtxt", 6: "xxxxxtxxxxtXtXXt", 10: "xxxxxxtXtXXXXtXt"}
PALABRA_K5 = "yxxxxyxxxxyXyXyX"
PALABRA_32 = "XtxtxtxxtxtXXXtXtXtxxtxxxtXtXXtX"


def chequeo_J_numerico(tope=3000):
    print(f"== 3a. Teorema J: verificacion numerica directa (primos p = 1 mod d, p <= {tope}, toda raiz de orden d)")
    P = primos_hasta(tope)
    for d, w in PALABRAS_IT.items():
        n = 0
        for p in P:
            if p % d != 1:
                continue
            for a in raices_orden(p, d):
                x = (a, 1)
                L = {"x": x, "X": inv_af(x, p), "t": (p - 1, 0)}
                assert es_ciclo_af(w, L, p), ("palabra IT falla", d, p, a)
                n += 1
        print(f"   IT d={d:>2} '{w}': ciclo simple de 16 en los {n} pares (p, a)")
    n = 0
    for p in P:
        if p % 5 != 1:
            continue
        for a in raices_orden(p, 5):
            x, y = (a, 0), (a * a % p, 1)
            L = {"x": x, "X": inv_af(x, p), "y": y, "Y": inv_af(y, p)}
            assert es_ciclo_af(PALABRA_K5, L, p), ("palabra K5 falla", p, a)
            n += 1
    print(f"   XX K5  '{PALABRA_K5}': ciclo simple de 16 en los {n} pares (p, a)")
    n = 0
    for p in P:
        if p > 600:
            break
        for d in range(7, p):
            if (p - 1) % d or (d % 2 == 0 and d < 12) or d in (8, 16, 32, 64, 128, 256, 512):
                continue
            for a in raices_orden(p, d):
                x = (a, 1)
                L = {"x": x, "X": inv_af(x, p), "t": (p - 1, 0)}
                assert es_ciclo_af(PALABRA_32, L, p), ("palabra 32 falla", p, d, a)
                n += 1
    print(f"   IT d>=7 impar / d>=12 par, palabra de 32: ciclo simple en los {n} pares (p, d, a) con p <= 600")


# ---- verificacion simbolica propia: polinomios en a con exponentes mod d, evaluados en raices primitivas
def chequeo_J_simbolico():
    print("== 3b. Teorema J: verificacion simbolica propia (normas sobre raices primitivas de la unidad)")

    def prefijos_simbolicos(palabra, letras, d):
        # elemento = (exponente del multiplicador mod d, polinomio b como dict exponente->coef)
        g = (0, {})
        res = [g]
        for ch in palabra:
            e2, B2 = letras[ch]
            e1, B1 = g
            B = dict(B1)
            for k, c in B2.items():
                kk = (k + e1) % d
                B[kk] = B.get(kk, 0) + c
            g = (e1 + e2) % d, {k: c for k, c in B.items() if c}
            res.append(g)
        return res

    def norma(Bdict, d):
        zetas = [cmath.exp(2j * cmath.pi * k / d) for k in range(1, d) if _gcd(k, d) == 1]
        val = 1
        for z in zetas:
            val *= sum(c * z ** k for k, c in Bdict.items())
        return round(val.real), abs(val.imag)

    def factores(n):
        n = abs(n)
        f, q = set(), 2
        while q * q <= n:
            while n % q == 0:
                f.add(q)
                n //= q
            q += 1
        if n > 1:
            f.add(n)
        return f

    def letras_af(d, x_exp, x_b, otras):
        # x = (a^x_exp, x_b) ; inversa simbolica: (a^-e, -a^-e * b)
        def inv(e, B):
            return ((-e) % d, {(k - e) % d: -c for k, c in B.items()})
        L = {"x": (x_exp, x_b), "X": inv(x_exp, x_b)}
        for nombre, (e, B) in otras.items():
            L[nombre] = (e, B)
            L[nombre.upper()] = inv(e, B)
        return L

    for d, w in PALABRAS_IT.items():
        # t = (-1, 0): si d es par, -1 = a^(d/2); si d es impar, -1 NO es potencia de a: usamos d' = 2d
        dd = d if d % 2 == 0 else 2 * d
        a_exp = 1 if d % 2 == 0 else 2              # en Z[zeta_{2d}], a = zeta^2 tiene orden d
        L = letras_af(dd, a_exp, {0: 1}, {"t": (dd // 2, {})})
        prefs = prefijos_simbolicos(w, L, dd)
        cierre_e, cierre_B = prefs[-1]
        # cierre: exponente 0 y B identicamente 0 en Z[zeta_dd] (norma 0)
        zetas_ok = all(abs(sum(c * cmath.exp(2j * cmath.pi * k * j / dd) for k, c in cierre_B.items())) < 1e-9
                       for j in range(1, dd) if _gcd(j, dd) == 1)
        malos = set()
        for i, j in combinations(range(len(w)), 2):
            (ei, Bi), (ej, Bj) = prefs[i], prefs[j]
            if ei != ej:
                continue
            D = dict(Bi)
            for k, c in Bj.items():
                D[k] = D.get(k, 0) - c
            D = {k: c for k, c in D.items() if c}
            N, err = norma(D, dd)
            assert err < 1e-6
            assert N != 0, ("dos vertices identicamente iguales", d, i, j)
            malos |= factores(N)
        print(f"   d={d:>2}: cierre exponente={cierre_e} y B=0 en raices primitivas: {cierre_e == 0 and zetas_ok}; "
              f"primos malos = {sorted(malos)}")
    # K5: x = (a,0), y = (a^2, 1), d = 5 (sin -1)
    L = {"x": (1, {}), "X": (4, {}), "y": (2, {0: 1}), "Y": (3, {3: -1})}
    prefs = prefijos_simbolicos(PALABRA_K5, L, 5)
    cierre_e, cierre_B = prefs[-1]
    zetas_ok = all(abs(sum(c * cmath.exp(2j * cmath.pi * k * j / 5) for k, c in cierre_B.items())) < 1e-9 for j in range(1, 5))
    malos = set()
    for i, j in combinations(range(16), 2):
        (ei, Bi), (ej, Bj) = prefs[i], prefs[j]
        if ei != ej:
            continue
        D = dict(Bi)
        for k, c in Bj.items():
            D[k] = D.get(k, 0) - c
        D = {k: c for k, c in D.items() if c}
        N, _ = norma(D, 5)
        assert N != 0
        malos |= factores(N)
    print(f"   K5  : cierre={cierre_e == 0 and zetas_ok}; primos malos = {sorted(malos)}")


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


if __name__ == "__main__":
    chequeo_G_H()
    chequeo_I()
    chequeo_J_numerico()
    chequeo_J_simbolico()
