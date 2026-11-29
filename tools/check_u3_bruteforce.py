"""
check_u3_bruteforce.py — Brute-force check of Lemma U3 on random abelian coverings: a simple C4 or C16 always exists.
"""
import random, sys
from itertools import product
V = [(j, p) for j in range(3) for p in range(4)]
E = [((j, p), (j, (p + 1) % 4)) for j in range(3) for p in range(4)]
E += [((0, 0), (1, 1)), ((0, 2), (1, 3)), ((1, 0), (2, 1)), ((1, 2), (2, 3))]
def ciclo(adj, v0, L):
    est = [(v0, (v0,))]
    while est:
        v, cam = est.pop()
        for w in adj[v]:
            if len(cam) == L:                  # camino de L vertices: cierra si la arista vuelve a v0
                if w == v0:
                    return True
                continue
            if w in cam:
                continue
            est.append((w, cam + (w,)))
    return False
def main(muestras=1500, semilla=3):
    rng = random.Random(semilla); res = {}
    for _ in range(muestras):
        mods = rng.choice([(2,), (3,), (4,), (5,), (6,), (2, 2), (3, 3), (8,), (2, 4)])
        vol = {e: tuple(rng.randrange(m) for m in mods) for e in E}
        if rng.random() < 0.3:                       # sesgo: voltajes con relaciones (casos dificiles)
            base = tuple(rng.randrange(m) for m in mods)
            for e in rng.sample(E, 8):
                vol[e] = tuple((rng.choice([0, 1, -1]) * b) % m for b, m in zip(base, mods))
        G = list(product(*[range(m) for m in mods]))
        adj = {(v, g): [] for v in V for g in G}
        for (u, w), a in vol.items():
            for g in G:
                h = tuple((p + q) % m for p, q, m in zip(g, a, mods))
                adj[(u, g)].append((w, h)); adj[(w, h)].append((u, g))
        cero = tuple(0 for _ in mods)
        # un ciclo de largo L pasa por algun vertice; por la accion de A basta revisar la fibra-0 de cada vertice base
        ok4 = any(ciclo(adj, (v, cero), 4) for v in V)
        ok = ok4 or any(ciclo(adj, (v, cero), 16) for v in V)
        assert ok, ("U3 sin C4 ni C16", mods, vol)
        res["C4" if ok4 else "C16"] = res.get("C4" if ok4 else "C16", 0) + 1
    print(f"   Lema U3: {muestras}/{muestras} cubrimientos abelianos al azar con C4 o C16: {res}")
if __name__ == "__main__":
    main()
