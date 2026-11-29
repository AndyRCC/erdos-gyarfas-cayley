"""
check_lemma_d1.py — Checks of Lemma D1 (the word (x^-1, t, x, t)^(2^r) is a cycle), of the smallest 2^k-cycle of
GL(2,3) with S = (1,4,9), and of three Cayley graphs of PSL(2,11) and PSL(2,13).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx  # noqa: E402
import cayley_core as eg  # noqa: E402
import vt_graphs as vt  # noqa: E402


def es_pot2(n):
    return n >= 1 and n & (n - 1) == 0


# ---------------------------------------------------------------- 1. GL(2,3)
def chequeo_gl23():
    G = eg.gl2(3, 2)
    S = (1, 4, 9)
    x, xi, t = S
    assert G.inv[x] == xi and G.orden[t] == 2
    print(f"GL(2,3) S={S}: ord(x)={G.orden[x]}, ord(xt)={G.orden[G.tabla[x][t]]}, |<S>|={G.tamano_subgrupo(S)}")
    print("   menor 2^k =", eg.menor_ciclo_potencia_2(G, S, 32)[0])
    # grafo de coclases g<x>
    coset = {}
    for g in range(G.n):
        if g not in coset:
            c = len(set(coset.values()))
            for y in (g, G.tabla[g][x], G.tabla[G.tabla[g][x]][x]):
                coset[y] = c
    B = nx.MultiGraph()
    for g in range(G.n):
        h = G.tabla[g][t]
        if g < h:
            B.add_edge(coset[g], coset[h])
    Bs = nx.Graph(B)
    MK = nx.LCF_graph(16, [5, -5], 8)
    print(f"   coclases: {B.number_of_nodes()} vertices, aristas={B.number_of_edges()}, simple={B.number_of_edges()==Bs.number_of_edges()},"
          f" cintura={nx.girth(Bs)}, isomorfo a Moebius-Kantor={nx.is_isomorphic(Bs, MK)}")


# ---------------------------------------------------------------- 2. D1 / D1'
def agl1_8():
    # F8 = F2[a]/(a^3+a+1), elementos 0..7 como bits
    def fmul(u, v):
        r = 0
        for i in range(3):
            if (v >> i) & 1:
                r ^= u << i
        for i in (4, 3):
            if (r >> i) & 1:
                r ^= 0b1011 << (i - 3)
        return r
    tr = tuple(z ^ 1 for z in range(8))
    m = tuple(fmul(2, z) for z in range(8))
    return eg.grupo_permutaciones([tr, m], "AGL(1,8)")


def chequeo_D1():
    grupos = [eg.alternante(4), eg.sl2(3), eg.simetrico(4), eg.gl2(3, 2), eg.alternante(5),
              eg.simetrico(5), eg.psl2(7), agl1_8()]
    nombres = ["A4", "SL(2,3)", "S4", "GL(2,3)", "A5", "S5", "PSL(2,7)", "AGL(1,8)"]
    for G, nom in zip(grupos, nombres):
        n_aplica = n_ciclo = n_xenD = n_conm = 0
        for tipo, S in eg.conjuntos_minimos(G):
            if tipo != "IT":
                continue
            x, xi, t = S
            u = G.tabla[G.tabla[xi][t]][x]          # u = x^-1 t x
            c = G.tabla[u][t]                       # c = u t = [x,t]
            r = G.orden[c]
            if not es_pot2(r):
                continue
            n_aplica += 1
            if c == 0:
                n_conm += 1
                assert eg.verificar_certificado(G, S, (x, t, xi, t))
                continue
            # D = <u,t>
            D = {0}
            frontera = [0]
            while frontera:
                v = frontera.pop()
                for s in (u, t):
                    w = G.tabla[v][s]
                    if w not in D:
                        D.add(w)
                        frontera.append(w)
            assert len(D) == 2 * r, (nom, len(D), r)
            if x in D:
                n_xenD += 1
                assert es_pot2(G.orden[x]) and G.orden[x] >= 4
            else:
                palabra = (xi, t, x, t) * r
                assert eg.verificar_certificado(G, S, palabra), (nom, S)
                n_ciclo += 1
        print(f"   {nom:>9}: IT con ord([x,t]) potencia de 2: {n_aplica:>5}  (conmutan {n_conm}, x en D {n_xenD}, ciclo D1 verificado {n_ciclo})")


# ---------------------------------------------------------------- 3. R2
def mat_a_perm(p, M):
    """Matriz (a,b,c,d) -> permutacion de P^1(F_p) = {0..p-1, inf=p}: z -> (az+b)/(cz+d)."""
    a, b, c, d = M
    inf = p
    img = []
    for z in range(p + 1):
        if z == inf:
            num, den = a, c
        else:
            num, den = (a * z + b) % p, (c * z + d) % p
        img.append(inf if den % p == 0 else (num * pow(den, -1, p)) % p)
    return tuple(img)


def chequeo_R2():
    casos = [(11, (0, 1, 10, 1), (0, 1, 10, 0)), (13, (0, 1, 12, 1), (0, 1, 12, 0)),
             (13, (0, 1, 12, 2), (0, 3, 4, 0))]
    for p, X, Tm in casos:
        x = mat_a_perm(p, X)
        t = mat_a_perm(p, Tm)
        gens = [x, vt.inversa(x), t]
        C = vt.CayleyPerm(gens)
        res = {}
        cache = {}
        for L in (4, 8, 16, 32):
            cyc = vt.ciclo_por_vertice(C.adj, 0, L, cache)
            res[L] = cyc
            if cyc is not None:
                pal = C.palabra_de_ciclo(cyc)
                assert vt.verificar_palabra_perm(gens, pal)
                break
        hallado = min((L for L in res if res[L] is not None), default=None)
        g = nx.girth(nx.Graph([(v, w) for v in range(C.n) for w in C.adj[v]]))
        print(f"   PSL(2,{p}) |<S>|={C.n} ord(x)={vt.orden(x)} ord(xt)={vt.orden(vt.mul(x, t))} cintura={g}: "
              f"C4={res.get(4) is not None} C8={res.get(8) is not None} C16={res.get(16) is not None} "
              f"menor 2^k={hallado}")


if __name__ == "__main__":
    print("== 1. GL(2,3)")
    chequeo_gl23()
    print("== 2. Lema D1 / D1'")
    chequeo_D1()
    print("== 3. R2 (construccion independiente por permutaciones)")
    chequeo_R2()
