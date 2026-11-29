"""
check_u3_random.py — Check of Lemma U3 (algebraic, plus 5 000 random abelian coverings): every abelian covering of the window
U_3 (three 4-cycles linked by pairs of edges) has a simple C4 or C16.
"""
import random
from collections import defaultdict

# Vértices (j, p) con j in {0, 1, 2}, p in {0, 1, 2, 3}.
# Aristas del árbol generador T (voltaje 0):
#   en cada Q_j: (j,0)-(j,1), (j,1)-(j,2), (j,2)-(j,3)
#   enlaces de árbol: (0,0)-(1,1) y (1,0)-(2,1)
# Co-aristas (base de H_1(U_3; Z) = Z^5, coordenadas (a0, a1, a2, g0, g1)):
#   (0,3)->(0,0): e_0 (a0)
#   (1,3)->(1,0): e_1 (a1)
#   (2,3)->(2,0): e_2 (a2)
#   (0,2)->(1,3): e_3 (g0)
#   (1,2)->(2,3): e_4 (g1)

CO_ARISTAS = {
    ((0, 3), (0, 0)): (1, 0, 0, 0, 0),
    ((1, 3), (1, 0)): (0, 1, 0, 0, 0),
    ((2, 3), (2, 0)): (0, 0, 1, 0, 0),
    ((0, 2), (1, 3)): (0, 0, 0, 1, 0),
    ((1, 2), (2, 3)): (0, 0, 0, 0, 1),
}

ARBOL = [
    ((0, 0), (0, 1)), ((0, 1), (0, 2)), ((0, 2), (0, 3)),
    ((1, 0), (1, 1)), ((1, 1), (1, 2)), ((1, 2), (1, 3)),
    ((2, 0), (2, 1)), ((2, 1), (2, 2)), ((2, 2), (2, 3)),
    ((0, 0), (1, 1)), ((1, 0), (2, 1)),
]

EDGE_VEC = {}
for u, v in ARBOL:
    EDGE_VEC[(u, v)] = (0, 0, 0, 0, 0)
    EDGE_VEC[(v, u)] = (0, 0, 0, 0, 0)
for (u, v), vec in CO_ARISTAS.items():
    EDGE_VEC[(u, v)] = vec
    EDGE_VEC[(v, u)] = tuple(-c for c in vec)


def verificar_caminata_exacta(nombre, caminata, relacion_vec):
    """Verifica que `caminata` (lista de 17 vértices de U_3) es:
    - una caminata cerrada de largo 16 en U_3 sin retrocesos (ni en el cierre),
    - de voltaje total 0 bajo la relación `relacion_vec` (a0, a1, a2, g0, g1) = alpha_0 * relacion_vec,
    - y que todo vértice base repetido tiene diferencia de altura = +-alpha_0 (luego simple para todo alpha_0 != 0).
    """
    assert len(caminata) == 17 and caminata[0] == caminata[-1]
    # Verificar aristas válidas y ausencia de retrocesos
    for i in range(16):
        u, v = caminata[i], caminata[i + 1]
        assert (u, v) in EDGE_VEC, f"{nombre}: arista inválida {u}->{v}"
        prev_u = caminata[(i - 1) % 16]
        assert v != prev_u, f"{nombre}: retroceso en paso {i}: {prev_u}->{u}->{v}"

    # Acumular altura en múltiplos de alpha_0
    h = 0
    alturas_por_v = defaultdict(list)
    for i in range(16):
        u, v = caminata[i], caminata[i + 1]
        alturas_por_v[u].append(h)
        vec = EDGE_VEC[(u, v)]
        dh = sum(a * b for a, b in zip(vec, relacion_vec))
        h += dh
    assert h == 0, f"{nombre}: voltaje total != 0 ({h})"

    diffs = set()
    for u, hs in alturas_por_v.items():
        for i in range(len(hs)):
            for j in range(i + 1, len(hs)):
                diffs.add(abs(hs[i] - hs[j]))
    assert diffs == {1}, f"{nombre}: diferencias de altura inesperadas {diffs}"
    print(f"[OK] {nombre:<38}: largo 16, sin retrocesos, vol=0, diffs={diffs}")


def verificar_lema_U3():
    # Los 4 casos residuales tras fallar C4 (a0,a1,a2 != 0) y las cuatro Theta(2,2,4):
    casos = [
        ("Caso 1: g0=0, a1=+a0; g1=0, a2=+a0",
         [(0,0),(0,1),(0,2),(0,3),(0,0),(0,1),(0,2),(1,3),(1,2),(2,3),(2,2),(2,1),(1,0),(1,3),(1,2),(1,1),(0,0)],
         (1, 1, 1, 0, 0)),
        ("Caso 2: g0=0, a1=+a0; g1=+a0, a2=-a0",
         [(0,0),(0,1),(0,2),(0,3),(0,0),(0,1),(0,2),(1,3),(1,2),(2,3),(2,0),(2,1),(1,0),(1,3),(1,2),(1,1),(0,0)],
         (1, 1, -1, 0, 1)),
        ("Caso 3: g0=+a0, a1=-a0; g1=0, a2=-a0",
         [(0,0),(0,1),(0,2),(0,3),(0,0),(0,1),(0,2),(1,3),(1,0),(2,1),(2,2),(2,3),(1,2),(1,3),(1,0),(1,1),(0,0)],
         (1, -1, -1, 1, 0)),
        ("Caso 4: g0=+a0, a1=-a0; g1=-a0, a2=+a0",
         [(0,0),(0,1),(0,2),(0,3),(0,0),(0,1),(0,2),(1,3),(1,0),(2,1),(2,0),(2,3),(1,2),(1,3),(1,0),(1,1),(0,0)],
         (1, -1, 1, 1, -1)),
    ]
    for nombre, cam, rel in casos:
        verificar_caminata_exacta(nombre, cam, rel)

    # También verificar en 5 000 cubrimientos abelianos aleatorios (incluyendo Z_2, Z_3, Z_4, Z_2^2, Z_5^2, Z)
    rng = random.Random(2026)
    grupos_test = [
        ("Z_2", (2,)), ("Z_3", (3,)), ("Z_4", (4,)), ("Z_2^2", (2, 2)),
        ("Z_5^2", (5, 5)), ("Z_6 x Z_2", (6, 2)), ("Z (rango 1)", (0,)),
    ]
    # Caminatas explícitas de las 4 Theta(2,2,4) por Lema E (largo 16):
    # Theta_A(0,1): P1=(0,0)-(0,1)-(0,2), P2=(0,0)-(0,3)-(0,2), P3=(0,0)-(1,1)-(1,2)-(1,3)-(0,2)
    # W = P1 P2^-1 P3 P1^-1 P2 P3^-1
    def theta_walk(P1, P2, P3):
        return P1[:-1] + list(reversed(P2))[:-1] + P3[:-1] + list(reversed(P1))[:-1] + P2[:-1] + list(reversed(P3))

    thetas_16 = [
        theta_walk([(0,0),(0,1),(0,2)], [(0,0),(0,3),(0,2)], [(0,0),(1,1),(1,2),(1,3),(0,2)]),
        theta_walk([(0,0),(0,1),(0,2)], [(0,0),(0,3),(0,2)], [(0,0),(1,1),(1,0),(1,3),(0,2)]),
        theta_walk([(1,0),(1,1),(1,2)], [(1,0),(1,3),(1,2)], [(1,0),(2,1),(2,2),(2,3),(1,2)]),
        theta_walk([(1,0),(1,1),(1,2)], [(1,0),(1,3),(1,2)], [(1,0),(2,1),(2,0),(2,3),(1,2)]),
    ]
    c4s = [
        [(0,0),(0,1),(0,2),(0,3),(0,0)],
        [(1,0),(1,1),(1,2),(1,3),(1,0)],
        [(2,0),(2,1),(2,2),(2,3),(2,0)],
    ]
    todas_c16 = thetas_16 + [c[1] for c in casos]

    def es_ciclo_simple(cam, vols, mods):
        k = len(mods)
        h = (0,) * k
        vis = set()
        for i in range(len(cam) - 1):
            u, v = cam[i], cam[i + 1]
            if (u, h) in vis:
                return False
            vis.add((u, h))
            vec = EDGE_VEC[(u, v)]
            nh = []
            for coord in range(k):
                val = h[coord] + sum(vec[t] * vols[t][coord] for t in range(5))
                if mods[coord] > 0:
                    val %= mods[coord]
                nh.append(val)
            h = tuple(nh)
        return h == (0,) * k

    total = 0
    for nom_g, mods in grupos_test:
        for _ in range(800):
            vols = [tuple(rng.randrange(m) if m > 0 else rng.randint(-5, 5) for m in mods) for _ in range(5)]
            ok = any(es_ciclo_simple(c, vols, mods) for c in c4s) or any(es_ciclo_simple(w, vols, mods) for w in todas_c16)
            assert ok, f"Fallo en {nom_g} con vols={vols}"
            total += 1
    print(f"[OK] {total}/{total} cubrimientos abelianos aleatorios (incl. Z_2, Z_4, Z_2^2, Z) cubiertos con C_4 o C_16!")


if __name__ == "__main__":
    verificar_lema_U3()
