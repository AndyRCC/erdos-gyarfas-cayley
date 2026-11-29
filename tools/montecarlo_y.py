"""
montecarlo_y.py — Check without lattice algebra: for each Y of the list, random abelian coverings with random voltages on
all edges (not normalized by a tree), in A = Z_n or Z_n x Z_m, and a brute-force search for 2^k-cycles.
"""
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vt_graphs as vt  # noqa: E402
from tree_search_engine import GRAFOS  # noqa: E402


def una_prueba(Y, rng):
    n, m = rng.choice([(k, 1) for k in range(2, 30)] + [(k, 2) for k in range(2, 12)] + [(k, k) for k in range(2, 6)])
    volt = [(rng.randrange(n), rng.randrange(m)) for _ in Y.aristas]
    A = [(i, j) for i in range(n) for j in range(m)]
    ix = {(v, g): k for k, (v, g) in enumerate((v, g) for v in range(Y.n) for g in A)}
    adj = [set() for _ in ix]
    for (u, w), (a, b) in zip(Y.aristas, volt):
        for g in A:
            h = ((g[0] + a) % n, (g[1] + b) % m)
            p, q = ix[(u, g)], ix[(w, h)]
            if q in adj[p]:
                return None                    # no simple: se descarta
            adj[p].add(q)
            adj[q].add(p)
    adj = [list(s) for s in adj]
    for v in range(Y.n):
        cache = {}
        for L in (4, 8, 16, 32):
            if vt.ciclo_por_vertice(adj, ix[(v, (0, 0))], L, cache) is not None:
                return L
    return "NINGUNO"


def main(por_grafo=400, semilla=8):
    rng = random.Random(semilla)
    for nombre in ("P3", "K33", "M8", "P5", "M10", "theta3", "K4", "Q3"):
        Y = GRAFOS[nombre]()
        c = Counter()
        while sum(c.values()) < por_grafo:
            r = una_prueba(Y, rng)
            if r is not None:
                c[r] += 1
        assert "NINGUNO" not in c, (nombre, c)
        print(f"   {Y.nombre:<7} {por_grafo} cubrimientos abelianos simples aleatorios: menor 2^k encontrado {dict(sorted(c.items()))}")


if __name__ == "__main__":
    main()
