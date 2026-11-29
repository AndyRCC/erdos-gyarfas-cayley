"""
check_lemma_g2_and_sharpness.py — 1. Lemma G'': if S meets an abelian normal subgroup A, there is a C4 or a C8 (certificate built from
   the statement, checked in groups where A has involutions).
2. Sharpness of the bound 32: the coverings Z^4/(N Z^4) of K_{3,3} = Cay(C6, {1, 5, 3}).
"""
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cayley_core as eg  # noqa: E402
import vt_graphs as vt  # noqa: E402
import lattices as R  # noqa: E402
from check_lemmas_g_h_i import casos_grupos, subgrupo  # noqa: E402


def chequeo_G2():
    print("== 1. Lema G'' (S toca A normal abeliano => C4 o C8, sin finitud)")
    extra = []
    G = eg.grupo_permutaciones([tuple(z ^ 1 for z in range(8)),
                                tuple([0, 2, 4, 6, 3, 1, 7, 5])], "AGL(1,8)")   # x->x+1, x->a x en F8
    A = subgrupo(G, [G.idx[tuple(z ^ k for z in range(8))] for k in (1, 2, 4)])
    extra.append((G, A, "AGL(1,8)/C2^3"))
    for G, A, nom in casos_grupos() + extra:
        cuenta = defaultdict(int)
        T, inv = G.tabla, G.inv
        for tipo, S in eg.conjuntos_minimos(G):
            inter = [s for s in S if s in A]
            if not inter:
                continue
            x = next((s for s in inter if G.orden[s] >= 3), None)
            if x is not None:
                continue                      # caso ya cubierto por el Lema G (check_lemmas_g_h_i.py)
            t = inter[0]
            for u in S:
                if u == t:
                    continue
                if u in A or G.conmutan(u, t):
                    pal, caso = (u, t, inv[u], t), "A2 (C4)"
                else:
                    v = T[T[inv[u]][t]][u]
                    assert v in A and G.orden[v] == 2 and G.conmutan(v, t)
                    if G.orden[u] == 2:
                        assert G.orden[T[u][t]] == 4
                        pal, caso = (u, t) * 4, "A3 con ord(ut) = 4 (C8)"
                    else:
                        pal, caso = (inv[u], t, u, t) * 2, "D1 con r = 1 (C8)"
                assert eg.verificar_certificado(G, S, pal), (nom, S, t, u, caso)
                cuenta[caso] += 1
        if cuenta:
            print(f"   {nom:<16} {dict(cuenta)}")


def chequeo_32(Ns=(2, 3, 4, 5, 6, 7, 8, 9)):
    print("== 2. Cubrimientos Z^4/(N Z^4) de K_{3,3} (grafos de Cayley de metabelianos de orden 6 N^4)")
    Y = R.Multigrafo("K33", 6, [(i, (i + 1) % 6) for i in range(6)] + [(i, i + 3) for i in range(3)])
    assert Y.beta == 4
    for N in Ns:
        HL = R.hnf([tuple(N if j == i else 0 for j in range(4)) for i in range(4)], 4)
        elems = [(a, b, c, d) for a in range(N) for b in range(N) for c in range(N) for d in range(N)]
        ix = {(v, g): k for k, (v, g) in enumerate((v, g) for v in range(6) for g in elems)}
        adj = [[] for _ in ix]
        for (u, w), vec in zip(Y.aristas, Y.edge_vec):
            for g in elems:
                h = tuple((x + y) % N for x, y in zip(g, vec))
                adj[ix[(u, g)]].append(ix[(w, h)])
                adj[ix[(w, h)]].append(ix[(u, g)])
        simple = all(len(set(a)) == 3 for a in adj)
        # busqueda exhaustiva desde un vertice de CADA una de las 6 fibras (A actua transitivamente en
        # cada fibra, asi que esto cubre todos los vertices sin usar la transitividad del grafo)
        menor = None
        cero = (0, 0, 0, 0)
        for L in (4, 8, 16, 32):
            if any(vt.ciclo_por_vertice(adj, ix[(v, cero)], L) is not None for v in range(6)):
                menor = L
                break
        print(f"   N = {N}: |V| = 6*N^4 = {6 * N ** 4:>6}, simple = {simple}, menor ciclo 2^k = {menor}", flush=True)
        if menor == 32:
            print(f"   -> primer N con menor 2^k = 32: N = {N}")
            return N


if __name__ == "__main__":
    chequeo_G2()
    chequeo_32()
