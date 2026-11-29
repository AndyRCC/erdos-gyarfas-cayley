"""
lemma_e.py — Computational test of Lemma E (lifting a theta in abelian coverings) in concrete groups.
"""
import os
import random
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cayley_core as eg  # noqa: E402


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


def es_ciclo_simple(G, inicio, palabra):
    v = inicio
    vistos = [v]
    for s in palabra:
        v = G.tabla[v][s]
        vistos.append(v)
    return vistos[-1] == inicio and len(set(vistos[:-1])) == len(palabra)


def probar_lema_E(G, A_gens, nombre, muestras=400, semilla=0):
    rng = random.Random(semilla)
    A = subgrupo(G, A_gens)
    assert all(G.tabla[G.tabla[G.inv[g]][a]][g] in A for g in range(G.n) for a in A), "A no es normal"
    assert all(G.conmutan(a, b) for a in A for b in A), "A no es abeliano"
    # clases laterales Ag (= gA)
    clase = {}
    k = 0
    for g in range(G.n):
        if g not in clase:
            for a in A:
                clase[G.tabla[a][g]] = k
            k += 1
    stats = defaultdict(int)
    for tipo, S in eg.conjuntos_minimos(G):
        imgs = [clase[s] for s in S]
        if len(set(imgs)) < len(S) or any(clase[s] == clase[0] for s in S):
            continue  # no es cubrimiento
        # grafo cociente con etiquetas: (clase, letra) -> clase
        nbr = defaultdict(dict)
        rep = {}
        for g in range(G.n):
            rep.setdefault(clase[g], g)
        for c, g in rep.items():
            for s in S:
                nbr[c][clase[G.tabla[g][s]]] = s     # etiqueta: el s que realiza la arista
        # thetas aleatorias: dos caminos simples v->w disjuntos + un tercero
        verts = list(nbr)
        for _ in range(muestras // 10):
            v = rng.choice(verts)
            caminos = caminos_simples_rand(nbr, v, rng, 60)
            por_w = defaultdict(list)
            for c in caminos:
                por_w[c[-1]].append(c)
            for w, lista in por_w.items():
                if w == v or len(lista) < 3:
                    continue
                trio = None
                for i in range(len(lista)):
                    for j in range(i + 1, len(lista)):
                        for l in range(j + 1, len(lista)):
                            P, Q, R = lista[i], lista[j], lista[l]
                            iP, iQ, iR = set(P[1:-1]), set(Q[1:-1]), set(R[1:-1])
                            if not (iP & iQ or iP & iR or iQ & iR):
                                trio = (P, Q, R)
                                break
                        if trio:
                            break
                    if trio:
                        break
                if not trio:
                    continue
                stats[(nombre, "thetas")] += 1
                P, Q, R = trio

                def letras(camino):
                    return [nbr[camino[i]][camino[i + 1]] for i in range(len(camino) - 1)]

                def rev(camino):
                    return list(reversed(camino))

                g0 = rep[v]
                ciclos = {"PQ": letras(P) + letras(rev(Q)), "PR": letras(P) + letras(rev(R)),
                          "QR": letras(Q) + letras(rev(R))}
                triviales = [nom for nom, pal in ciclos.items() if es_ciclo_simple(G, g0, pal)]
                for nom, pal in ciclos.items():
                    # voltaje trivial <=> la caminata cierra en el levantamiento
                    v_ = g0
                    for s in pal:
                        v_ = G.tabla[v_][s]
                    if v_ == g0:
                        assert es_ciclo_simple(G, g0, pal), "Lema E falla (caso trivial)"
                if triviales:
                    stats[(nombre, "ciclo trivial levantado")] += 1
                else:
                    hexa = letras(P) + letras(rev(Q)) + letras(R) + letras(rev(P)) + letras(Q) + letras(rev(R))
                    assert len(hexa) == 2 * (len(P) + len(Q) + len(R) - 3)
                    assert es_ciclo_simple(G, g0, hexa), ("Lema E FALLA (hexagono)", nombre, S, trio)
                    stats[(nombre, "hexagono levantado")] += 1
                break
    return stats


def caminos_simples_rand(nbr, v, rng, cuantos, maxlen=9):
    res = []
    for _ in range(cuantos):
        c = [v]
        L = rng.randint(1, maxlen)
        for _ in range(L):
            opciones = [w for w in nbr[c[-1]] if w not in c]
            if not opciones:
                break
            c.append(rng.choice(opciones))
        if len(c) >= 2:
            res.append(tuple(c))
    return list(set(res))


def explorar_conmutadores(G, nombre):
    """XX: ¿(x^-1, y^-1, x, y)^{2^r} es ciclo si ord([x,y]) = 2^r?
       III: ¿(a,b,a,c)^m es ciclo si m = ord(abac) es potencia de 2?"""
    res = defaultdict(int)
    for tipo, S in eg.conjuntos_minimos(G):
        if tipo == "XX":
            x, xi, y, yi = S
            c = G.tabla[G.tabla[G.tabla[xi][yi]][x]][y]
            r = G.orden[c]
            if r & (r - 1) == 0 and r >= 1:
                ok = es_ciclo_simple(G, 0, (xi, yi, x, y) * r)
                res[("XX", ok)] += 1
        elif tipo == "III":
            a, b, c = S
            for (u, v, w) in ((a, b, c), (b, a, c), (c, a, b)):
                m = G.orden[G.tabla[G.tabla[G.tabla[u][v]][u]][w]]
                if m & (m - 1) == 0:
                    ok = es_ciclo_simple(G, 0, (u, v, u, w) * m)
                    res[("III", ok)] += 1
    print(f"   {nombre:>9}: " + ", ".join(f"{k[0]} {'ciclo' if k[1] else 'NO ciclo'}: {v}" for k, v in sorted(res.items())))


if __name__ == "__main__":
    print("== 1. Lema E (theta-levantamiento en cubrimientos abelianos)")
    casos = []
    G = eg.agl1(7, 3)                          # A = traslaciones C7
    casos.append((G, [G.idx[tuple((z + 1) % 7 for z in range(7))]], "AGL(1,7)/C7"))
    G = eg.agl1(11, 2)                         # A = C11
    casos.append((G, [G.idx[tuple((z + 1) % 11 for z in range(11))]], "AGL(1,11)/C11"))
    G = eg.alternante(4)                       # A = V4 (abeliano, orden par: el lema no pide impar)
    casos.append((G, [G.idx[eg.ciclo_perm(4, (0, 1), (2, 3))], G.idx[eg.ciclo_perm(4, (0, 2), (1, 3))]], "A4/V4"))
    G = eg.simetrico(4)
    casos.append((G, [G.idx[eg.ciclo_perm(4, (0, 1), (2, 3))], G.idx[eg.ciclo_perm(4, (0, 2), (1, 3))]], "S4/V4"))
    # (C3 x C3) x| C4 actuando en 9 puntos: z -> M z + b sobre F3^2  (A = traslaciones)
    pts = [(i, j) for i in range(3) for j in range(3)]
    ix = {p: k for k, p in enumerate(pts)}
    t1 = tuple(ix[((i + 1) % 3, j)] for (i, j) in pts)
    t2 = tuple(ix[(i, (j + 1) % 3)] for (i, j) in pts)
    rot = tuple(ix[((-j) % 3, i)] for (i, j) in pts)       # orden 4
    G = eg.grupo_permutaciones([t1, t2, rot], "C3^2:C4")
    casos.append((G, [G.idx[t1], G.idx[t2]], "C3^2:C4/C3^2"))
    for G, Ag, nom in casos:
        st = probar_lema_E(G, Ag, nom)
        print("   ", nom, dict((k[1], v) for k, v in st.items()))
    print("== 2. ¿Reglas de conmutador para XX y III?")
    for G, nom in ((eg.alternante(5), "A5"), (eg.psl2(7), "PSL(2,7)"), (eg.simetrico(5), "S5"),
                   (eg.gl2(3, 2), "GL(2,3)"), (eg.sl2(5), "SL(2,5)")):
        explorar_conmutadores(G, nom)
    print("== 3. D7 con reflexiones a: z->-z, b: z->-z+1, c: z->-z+3")
    D7 = eg.grupo_permutaciones([tuple((-z) % 7 for z in range(7)), tuple((-z + 1) % 7 for z in range(7))], "D7")
    a = D7.idx[tuple((-z) % 7 for z in range(7))]
    b = D7.idx[tuple((-z + 1) % 7 for z in range(7))]
    c = D7.idx[tuple((-z + 3) % 7 for z in range(7))]
    S = (a, b, c)
    print("   ord(ab), ord(ac), ord(bc) =", D7.orden[D7.tabla[a][b]], D7.orden[D7.tabla[a][c]], D7.orden[D7.tabla[b][c]])
    L, cert = eg.menor_ciclo_potencia_2(D7, S, 32)
    nombres = {a: "a", b: "b", c: "c"}
    print("   menor 2^k =", L, " certificado:", "".join(nombres[s] for s in cert))
    # ciclos dirigidos en Cay(K,{ab,ac}) con K = <ab,ac> = C7: sumas de 1 y 3 mod 7
    from itertools import product
    largos = [n for n in (2, 4) if any(sum(w) % 7 == 0 for w in product((1, 3), repeat=n))]
    print("   ciclos dirigidos de largo 2 o 4 en Cay(C7,{+1,+3}):", largos or "ninguno (y 8 > 7 es imposible)")
