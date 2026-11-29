"""
check_lemma_l2.py — Check of Lemma L2: every simple regular abelian covering of M4^dbl (the 4-cycle 0-1-2-3 plus double
edges 0=2 and 1=3) has a C4 or a C8. Derived graphs for random voltages in Z_n x Z_m, exhaustive search.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vt_graphs as vt  # noqa: E402


def derivado(n, m, volt):
    """volt: lista de (u, w, (a, b)) aristas dirigidas u->w con voltaje en Z_n x Z_m."""
    A = [(i, j) for i in range(n) for j in range(m)]
    ix = {(v, g): k for k, (v, g) in enumerate((v, g) for v in range(4) for g in A)}
    adj = [set() for _ in ix]
    multi = False
    for u, w, (a, b) in volt:
        for g in A:
            h = ((g[0] + a) % n, (g[1] + b) % m)
            p, q = ix[(u, g)], ix[(w, h)]
            if q in adj[p]:
                multi = True
            adj[p].add(q)
            adj[q].add(p)
    return [list(s) for s in adj], ix, A, multi


def main(muestras=1500, semilla=2):
    rng = random.Random(semilla)
    hechos = 0
    while hechos < muestras:
        n, m = rng.choice([(k, 1) for k in range(3, 40)] + [(k, 2) for k in range(2, 20)] + [(k, k) for k in range(2, 7)])
        r = lambda: (rng.randrange(n), rng.randrange(m))  # noqa: E731
        d30 = r()
        pi, ka, pi2, ka2 = r(), r(), r(), r()
        if pi == ka or pi2 == ka2:
            continue
        volt = [(0, 1, (0, 0)), (1, 2, (0, 0)), (2, 3, (0, 0)), (3, 0, d30),
                (0, 2, pi), (0, 2, ka), (1, 3, pi2), (1, 3, ka2)]
        adj, ix, A, multi = derivado(n, m, volt)
        if multi:
            continue
        hallado = False
        for v in range(4):
            cache = {}
            for L in (4, 8):
                if vt.ciclo_por_vertice(adj, ix[(v, (0, 0))], L, cache) is not None:
                    hallado = True
                    break
            if hallado:
                break
        assert hallado, ("L2 FALLA", n, m, volt)
        hechos += 1
    print(f"Lema L2: {hechos} cubrimientos abelianos simples aleatorios de M4^dbl, todos con C4 o C8 (fuerza bruta)")


if __name__ == "__main__":
    main()
