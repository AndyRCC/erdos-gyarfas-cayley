"""
test_cayley_core.py — Tests of cayley_core.py against an independent brute force (networkx.simple_cycles).
Run from the repository root: python tools/test_cayley_core.py
"""
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import networkx as nx  # noqa: E402
import cayley_core as eg  # noqa: E402


def grafo_nx(G, S):
    """Componente de e en Cay(G,S) como grafo de networkx."""
    H = nx.Graph()
    vistos, pila = {0}, [0]
    while pila:
        v = pila.pop()
        for s in S:
            w = G.tabla[v][s]
            H.add_edge(v, w)
            if w not in vistos:
                vistos.add(w)
                pila.append(w)
    return H


def longitudes_bruta(H, Lmax):
    return {len(c) for c in nx.simple_cycles(H, length_bound=Lmax)}


def test_ordenes():
    esperado = {
        "S4": (eg.simetrico(4), 24), "A4": (eg.alternante(4), 12), "S5": (eg.simetrico(5), 120),
        "A5": (eg.alternante(5), 60), "PSL(2,7)": (eg.psl2(7), 168), "SL(2,3)": (eg.sl2(3), 24),
        "SL(2,5)": (eg.sl2(5), 120), "GL(2,3)": (eg.gl2(3, 2), 48), "AGL(1,7)": (eg.agl1(7, 3), 42),
    }
    for nombre, (G, n) in esperado.items():
        assert G.n == n, (nombre, G.n, n)
    print("ok  ordenes de grupos")


def test_contra_fuerza_bruta(semilla=1, muestras=40):
    rng = random.Random(semilla)
    grupos = [eg.simetrico(4), eg.alternante(4), eg.sl2(3),
              eg.grupo_permutaciones([eg.ciclo_perm(5, (0, 1, 2, 3, 4)), eg.ciclo_perm(5, (1, 4), (2, 3))]),  # D5
              eg.grupo_permutaciones([eg.ciclo_perm(6, (0, 1, 2, 3, 4, 5)), eg.ciclo_perm(6, (1, 5), (2, 4))]),  # D6
              eg.agl1(5, 2)]
    comparaciones = 0
    for G in grupos:
        todos = list(eg.conjuntos_minimos(G))
        rng.shuffle(todos)
        for tipo, S in todos[:muestras]:
            H = grafo_nx(G, S)
            Lmax = 16 if H.number_of_nodes() <= 24 else 8
            bruta = longitudes_bruta(H, Lmax)
            for L in (4, 8, 16):
                if L > Lmax:
                    continue
                cert = eg.buscar_ciclo(G, S, L)
                mio = cert is not None
                assert mio == (L in bruta), (G.n, tipo, S, L, mio, sorted(bruta))
                if mio:
                    assert eg.verificar_certificado(G, S, cert)
                comparaciones += 1
    print(f"ok  buscador == fuerza bruta en {comparaciones} comparaciones")


def test_lema_A():
    """Todo certificado del Lema A debe ser un ciclo valido (prueba empirica del lema)."""
    n_cert = 0
    for G in (eg.simetrico(4), eg.alternante(5), eg.sl2(3), eg.agl1(7, 3), eg.gl2(3, 2)):
        for tipo, S in eg.conjuntos_minimos(G):
            r = eg.certificado_facil(G, S)
            if r is not None:
                L, palabra, _ = r
                assert eg.verificar_certificado(G, S, palabra), (G.nombre, S, r)
                n_cert += 1
    print(f"ok  Lema A: {n_cert} certificados faciles verificados")


def test_verificador_rechaza():
    G = eg.simetrico(4)
    t = G.idx[eg.ciclo_perm(4, (0, 1))]
    c = G.idx[eg.ciclo_perm(4, (0, 1, 2, 3))]
    S = (t, c, G.inv[c])
    assert not eg.verificar_certificado(G, S, (t, t))               # largo 2
    assert not eg.verificar_certificado(G, S, (t, t, t, t))         # repite vertices
    assert eg.verificar_certificado(G, S, (c, c, c, c))             # orden 4 -> C4
    assert not eg.verificar_certificado(G, (t,), (c, c, c, c))      # letra fuera de S
    assert not eg.verificar_certificado(G, (t, c), (c, c, c, c))    # S no simetrico
    assert not eg.verificar_certificado(G, (0, t, c, G.inv[c]), (c, c, c, c))  # e en S
    print("ok  verificador rechaza palabras invalidas")


def truncacion(B):
    """Truncacion de un grafo cubico simple B: cada vertice -> triangulo."""
    T = nx.Graph()
    vec = {v: list(B.neighbors(v)) for v in B}
    for v, ns in vec.items():
        T.add_edges_from([((v, 0), (v, 1)), ((v, 1), (v, 2)), ((v, 0), (v, 2))])
        for i, w in enumerate(ns):
            T.add_edge((v, i), (w, vec[w].index(v)))
    return T


def test_lema_C(semilla=7, muestras=12, Lmax=18):
    """Lema C: T(B) tiene ciclo de largo L  <=>  L = 3  o  B tiene ciclo de largo k con 2k <= L <= 3k."""
    rng = random.Random(semilla)
    for _ in range(muestras):
        n = rng.choice([8, 10, 12, 14])
        B = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        largos_B = longitudes_bruta(B, Lmax // 2)
        predicho = {3} | {L for k in largos_B for L in range(2 * k, 3 * k + 1) if L <= Lmax}
        real = longitudes_bruta(truncacion(B), Lmax)
        assert real == predicho, (n, sorted(real), sorted(predicho))
    print(f"ok  Lema C (truncacion) en {muestras} grafos cubicos aleatorios, largos <= {Lmax}")


def test_grafos_vt(semilla=3, muestras=15):
    """vt_graphs.ciclo_por_vertice == fuerza bruta (ciclos por el vertice 0, largos 3..12)."""
    import vt_graphs as vt
    rng = random.Random(semilla)
    comp = 0
    for _ in range(muestras):
        n = rng.choice([10, 12, 14, 16])
        B = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        adj = [list(B.neighbors(v)) for v in range(n)]
        por0 = {len(c) for c in nx.simple_cycles(B, length_bound=12) if 0 in c}
        for L in range(3, 13):
            cyc = vt.ciclo_por_vertice(adj, 0, L)
            assert (cyc is not None) == (L in por0), (n, L)
            if cyc is not None:
                assert len(set(cyc)) == L and cyc[0] == 0
                assert all(cyc[(i + 1) % L] in adj[cyc[i]] for i in range(L))
            comp += 1
    print(f"ok  vt_graphs.ciclo_por_vertice == fuerza bruta en {comp} comparaciones (largos 3..12)")


def test_regla_conmutador_XX():
    """Lema F: tipo XX, si ord([x,y]) = 2^r entonces (x^-1,y^-1,x,y)^(2^r) es ciclo
    o el Lema A da un ciclo 2^k."""
    n = 0
    for G in (eg.alternante(5), eg.psl2(7), eg.simetrico(5), eg.gl2(3, 2), eg.sl2(5), eg.agl1(7, 3)):
        for tipo, S in eg.conjuntos_minimos(G):
            if tipo != "XX":
                continue
            x, xi, y, yi = S
            c = G.tabla[G.tabla[G.tabla[xi][yi]][x]][y]
            r = G.orden[c]
            if r & (r - 1):
                continue
            pal = (xi, yi, x, y) * r
            assert eg.verificar_certificado(G, S, pal) or eg.certificado_facil(G, S) is not None, (G.nombre, S)
            n += 1
    print(f"ok  Lema F (conmutador XX) en {n} casos")


if __name__ == "__main__":
    test_ordenes()
    test_verificador_rechaza()
    test_lema_A()
    test_lema_C()
    test_grafos_vt()
    test_regla_conmutador_XX()
    test_contra_fuerza_bruta()
    print("TODAS LAS PRUEBAS PASARON")
