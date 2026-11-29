"""
symbolic_levels.py — Symbolic tool for subcases A1 and A2: in K = A0 <g>, a vertex b g^j is (P, j) with b = P(u) a, and a
candidate's validity depends only on which polynomials vanish on a.
"""
from collections import defaultdict


def poly_norm(P):
    """P: dict exp -> coef (sin ceros). Devuelve tupla canonica (coeficientes desde grado 0) o None si P = 0."""
    P = {e: c for e, c in P.items() if c}
    if not P:
        return None
    m = min(P)
    coefs = [0] * (max(P) - m + 1)
    for e, c in P.items():
        coefs[e - m] = c
    if coefs[-1] < 0:
        coefs = [-c for c in coefs]
    return tuple(coefs)


def sumar(P, Q, sQ=1):
    R = defaultdict(int, P)
    for e, c in Q.items():
        R[e] += sQ * c
    return {e: c for e, c in R.items() if c}


def desplazar(P, k):
    return {e + k: c for e, c in P.items()}


def paso(modelo, v, letra):
    P, j = v
    if modelo == "A1":
        if letra == "x":
            return (sumar(P, {j: 1}), j)
        if letra == "X":
            return (sumar(P, {j: -1}), j)
        if letra == "y":
            return (P, j + 1)
        if letra == "Y":
            return (P, j - 1)
    if modelo == "A2":
        if letra == "x":
            return (P, j + 1)
        if letra == "X":
            return (P, j - 1)
        if letra == "y":
            return (sumar(P, {j + 1: 1}), j + 1)
        if letra == "Y":
            return (sumar(P, {j: -1}), j - 1)
    raise ValueError(letra)


def vertices(modelo, palabra):
    v = ({}, 0)
    vs = [v]
    for L in palabra:
        v = paso(modelo, v, L)
        vs.append(v)
    return vs[:-1], vs[-1]


def colisiones(A, B, excluir=()):
    """Polinomios P_a - P_b para vertices de A y B en el mismo nivel (pares no excluidos)."""
    out = set()
    for i, (P, j) in enumerate(A):
        for k, (Q, l) in enumerate(B):
            if j == l and (i, k) not in excluir:
                n = poly_norm(sumar(P, Q, -1))
                out.add(n if n is not None else "CERO")
    return out


def ciclo(vs):
    out = set()
    for i in range(len(vs)):
        for k in range(i + 1, len(vs)):
            if vs[i][1] == vs[k][1]:
                n = poly_norm(sumar(vs[i][0], vs[k][0], -1))
                out.add(n if n is not None else "CERO")
    return out


def trasladar(vs, k):
    """v_k^-1 * (P, j) = (u^-j_k (P - P_k), j - j_k)."""
    Pk, jk = vs[k]
    return [(desplazar(sumar(P, Pk, -1), -jk), j - jk) for P, j in vs]


def candidato_traslado(modelo, palabra, k):
    vs, fin = vertices(modelo, palabra)
    if fin[1] != 0:
        return None
    req = set()
    n = poly_norm(fin[0])
    if n is not None:
        req.add(n)
    tr = trasladar(vs, k)
    # tr[k] = (0, 0) = e: el unico vertice comun permitido es e, que en C es el indice 0 y en tr el k
    proh = ciclo(vs) | colisiones(vs, tr, excluir={(0, k)})
    return {"req": req, "proh": proh, "niveles": (min(j for _, j in vs + tr), max(j for _, j in vs + tr))}


def candidato_par(modelo, p1, p2):
    v1, f1 = vertices(modelo, p1)
    v2, f2 = vertices(modelo, p2)
    if f1[1] != 0 or f2[1] != 0 or len(p1) != len(p2):
        return None
    req = {n for n in (poly_norm(f1[0]), poly_norm(f2[0])) if n is not None}
    proh = ciclo(v1) | ciclo(v2) | colisiones(v1, v2, excluir={(0, 0)})
    return {"req": req, "proh": proh, "niveles": (min(j for _, j in v1 + v2), max(j for _, j in v1 + v2))}


def evaluar_en_modulo(cand, anula):
    """anula(P) -> True si P(u) a = 0 en el modulo concreto. El candidato vale si cumple req y evita proh."""
    if "CERO" in cand["proh"]:
        return False
    return all(anula(P) for P in cand["req"]) and not any(anula(P) for P in cand["proh"])
