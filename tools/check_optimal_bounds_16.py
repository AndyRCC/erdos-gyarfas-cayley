"""
check_optimal_bounds_16.py — Check of the optimality of the bound 16 (result R6): K405 = F3[t]/(Phi_5) x| C5 (odd order 405,
metabelian) has no C4 or C8 for x = (0,1), y = (e0,2); and the smallest dihedral group with three
reflections and no C4 or C8.
"""
import os
import sys
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cayley_core as eg  # noqa: E402
import vt_graphs as vt  # noqa: E402

# ---------------------------------------------------------------- 1. K405
P = 3
PHI = (1, 1, 1, 1)          # t^4 = -(1 + t + t^2 + t^3)


def mult_t(v):
    """v en F3[t]/(t^4+t^3+t^2+t+1) como (a0,a1,a2,a3); devuelve t*v."""
    a0, a1, a2, a3 = v
    # t*v = a0 t + a1 t^2 + a2 t^3 + a3 t^4, con t^4 = -1 - t - t^2 - t^3
    return ((-a3) % P, (a0 - a3) % P, (a1 - a3) % P, (a2 - a3) % P)


def pot_t(v, i):
    for _ in range(i % 5):
        v = mult_t(v)
    return v


def mul405(g, h):
    (v, i), (w, j) = g, h
    tw = pot_t(w, i)
    return (tuple((a + b) % P for a, b in zip(v, tw)), (i + j) % 5)


def chequeo_K405():
    print("== 1. K405 = F3[t]/(Phi_5) x| C5")
    x = ((0, 0, 0, 0), 1)
    y = ((1, 0, 0, 0), 2)
    G = eg.Grupo([x, y], mul405, ((0, 0, 0, 0), 0), "K405")
    xi, yi = G.idx[x], G.idx[y]
    S = (xi, G.inv[xi], yi, G.inv[yi])
    T = G.tabla
    # derivado: generado por conmutadores; verificar que es abeliano
    conm = {T[T[T[G.inv[a]][G.inv[b]]][a]][b] for a in range(G.n) for b in (xi, yi)}
    D = {0}
    fr = [0]
    while fr:
        v = fr.pop()
        for c in conm:
            w = T[v][c]
            if w not in D:
                D.add(w)
                fr.append(w)
    abel = all(T[a][b] == T[b][a] for a in D for b in D)
    print(f"   |K| = {G.n} (impar: {G.n % 2 == 1}); ord(x) = {G.orden[xi]}, ord(y) = {G.orden[yi]}; "
          f"|K'| = {len(D)}, K' abeliano: {abel}")
    L, cert = eg.menor_ciclo_potencia_2(G, S, 32)
    print(f"   menor ciclo 2^k (busqueda exhaustiva desde e; el grafo es de Cayley) = {L}")
    # figure-eight por traslacion: C = cert (un C16 por e); buscar v en C con C ∩ v^-1 C = {e}
    def vertices(pal):
        v = 0
        vs = [0]
        for s in pal[:-1]:
            v = T[v][s]
            vs.append(v)
        return vs
    fig = None
    cyc = cert
    for intento in range(2):
        C = vertices(cyc)
        Cs = set(C)
        for v in C[1:]:
            vi = G.inv[v]
            trasl = {T[vi][u] for u in C}
            if Cs & trasl == {0}:
                fig = (cyc, v)
                break
        if fig:
            break
    if fig:
        print(f"   figure-eight de dos C16 por traslacion: SI (C ∩ v^-1 C = {{e}}, |C ∪ v^-1 C| = 31)")
    else:
        print("   (el primer C16 hallado no da figure-eight por traslacion; ver la otra palabra)")
    # la otra palabra, en ambas convenciones de producto
    nombre = {"x": xi, "X": G.inv[xi], "y": yi, "Y": G.inv[yi]}
    w = "xxyxxyxxyxxYxYxY"
    for etiqueta, pal in (("directa", [nombre[c] for c in w]), ("invertida", [nombre[c] for c in reversed(w)])):
        ok = eg.verificar_certificado(G, S, pal)
        if ok:
            C = vertices(pal)
            v = C[11]
            trasl = {T[G.inv[v]][u] for u in C}
            print(f"   otra palabra ({etiqueta}): C16 = {ok}; con v = prefijo de 11: |C ∩ v^-1 C| = "
                  f"{len(set(C) & trasl)}, |C ∪ v^-1 C| = {len(set(C) | trasl)}")
    return L


# ---------------------------------------------------------------- 2. diedricos
def haar_min(n, cents, Lmax=16):
    adj = [None] * (2 * n)
    for u in range(n):
        adj[u] = [n + (u + d) % n for d in cents]
        adj[n + u] = [(u - d) % n for d in cents]
    cache = {}
    L = 4
    while L <= Lmax:
        if vt.ciclo_por_vertice(adj, 0, L, cache) is not None:
            return L
        L *= 2
    return None


def chequeo_diedricos(nmax=19):
    print("== 2. D_n con tres reflexiones: menor 2^k en el peor caso (todas las ternas de centros {0,b,c})")
    for n in range(3, nmax + 1):
        peor, ejemplo = 0, None
        for b, c in combinations(range(1, n), 2):
            m = haar_min(n, (0, b, c))
            m = m if m is not None else 99
            if m > peor:
                peor, ejemplo = m, (0, b, c)
        print(f"   n = {n:>2} (orden {2 * n:>2}): peor menor 2^k = {peor}  (centros {ejemplo})")


if __name__ == "__main__":
    chequeo_K405()
    chequeo_diedricos()
