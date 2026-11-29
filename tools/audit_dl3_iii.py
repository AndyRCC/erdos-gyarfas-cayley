"""
audit_dl3_iii.py — Checks of the hand-proved lemmas of DL3-III.
Part A: Lemma D-III (cases 2 and 3) in the universal groups.
Part B: D-III in actual groups built with GAP (split and non-split).
Part C: Lemma A1-III, enumeration of every K with a generator in K'.
"""
import json
import os
import sys
from collections import deque
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ------------------------------------------------------------------ PARTE A
ALFA = (-1, 0)
GAMMA = (-1, 1)
ID = (1, 0)


def comp(g, h):                       # g o h  (afines n -> s n + t)
    return (g[0] * h[0], g[0] * h[1] + g[1])


def actuar_M(g, m):                   # g . sum c_t e_t
    s, t = g
    return {s * u + t: s * c for u, c in m.items()}


def suma_M(m1, m2):
    r = dict(m1)
    for k, c in m2.items():
        r[k] = r.get(k, 0) + c
        if r[k] == 0:
            del r[k]
    return r


LETRAS_U = {"a": ({}, ALFA), "c": ({}, GAMMA), "b": ({0: -1}, ALFA)}   # b = alpha . zeta = (alpha.e_0, alpha)


def mult_U(x, y):
    return (suma_M(x[0], actuar_M(x[1], y[0])), comp(x[1], y[1]))


def prefijos_U(palabra):
    P = [({}, ID)]
    for s in palabra:
        P.append(mult_U(P[-1], LETRAS_U[s]))
    return P


def anchura(gs):
    """max - min + 1 de t por signo."""
    a = 0
    for s in (1, -1):
        ts = [g[1] for g in gs if g[0] == s]
        if ts:
            a = max(a, max(ts) - min(ts) + 1)
    return a


def chi(g, eps):
    """caracter de D_inf: alpha -> -1, gamma -> eps; (1, t) = rho^-t con rho = alpha gamma (traslacion -1)."""
    s, t = g
    v = (-eps) ** abs(t)
    return v if s == 1 else -v


def mult_G(x, y, eps):
    return (x[0] + chi(x[1], eps) * y[0], comp(x[1], y[1]))


def prefijos_G(palabra, eps):
    let = {"a": (0, ALFA), "c": (0, GAMMA), "b": (-1, ALFA)}
    P = [(0, ID)]
    for s in palabra:
        P.append(mult_G(P[-1], let[s], eps))
    return P


def parte_A():
    print("PARTE A — D-III en el grupo universal")
    ok = True
    # caso 1: z^2 = e -> abab
    # caso 2: palabra en U; se listan las diferencias en M dentro de cada clase de D_inf
    W2 = "ababcabcbabacbac"
    P = prefijos_U(W2)
    fin = P[-1]
    gs = [p[1] for p in P[:-1]]
    print(f"  caso 2: {W2}: final = {fin}, anchura = {anchura(gs)}, clases D_inf = {sorted(set(gs))}")
    # z = e_0, w = -e_1  ->  m = p e_0 + q e_1 corresponde a z^p w^(-q)
    difs = set()
    for i in range(16):
        for j in range(i + 1, 16):
            if P[i][1] == P[j][1]:
                # P_i^-1 P_j = g^-1 (m_j - m_i) g: es trivial sii m_j - m_i lo es en N
                d = suma_M(P[j][0], {k: -c for k, c in P[i][0].items()})
                assert set(d) <= {0, 1}, d
                difs.add((d.get(0, 0), -d.get(1, 0)))
    print(f"  caso 2: diferencias (p, q) con P_i^-1 P_j = z^p w^q: {sorted(difs)}")
    seis = {(p, q) for p in range(3) for q in range(2)}
    resta6 = {(p1 - p2, q1 - q2) for (p1, q1) in seis for (p2, q2) in seis} - {(0, 0)}
    assert difs <= resta6, "caso 2: diferencia fuera de las del conjunto de 6"
    assert fin == ({}, ID) and anchura(gs) <= 3
    # caso 3
    palabras = [("abababcbcabcabac", +1, "ge4"), ("ababcbabcbabacbc", +1, "3"),
                ("abababcacabcbabc", -1, "ge4"), ("babcababcbcbabac", -1, "3")]
    for w, eps, orden in palabras:
        P = prefijos_G(w, eps)
        k, g = P[-1]
        gs = [p[1] for p in P[:-1]]
        an = anchura(gs)
        difs = []
        for i in range(16):
            for j in range(i + 1, 16):
                if P[i][1] == P[j][1]:
                    difs.append(P[j][0] - P[i][0])
        if orden == "ge4":
            cierra = (g == ID and k == 0)
            simple = all(1 <= abs(x) <= 3 for x in difs)
        else:
            cierra = (g == ID and k % 3 == 0)
            simple = all(x % 3 != 0 for x in difs)
        # control cruzado con el modelo universal: imagen de e_t en Gamma_eps es (-eps)^t
        Pu = prefijos_U(w)
        imag = sum(c * (-eps) ** abs(t) for t, c in Pu[-1][0].items())
        coh = (imag == k and Pu[-1][1] == g)
        res = cierra and simple and an <= 3 and coh
        ok &= res
        print(f"  caso 3 eps={eps:+d} ord(z) {'>= 4' if orden == 'ge4' else '= 3 '}: {w}  cierra={cierra} "
              f"simple={simple} anchura={an} difs={sorted(set(difs))} -> {'OK' if res else 'FALLA'}")
    return ok


# ------------------------------------------------------------------ PARTE B (GAP)
def parte_B():
    from gap_tools import ejecutar_gap
    print("PARTE B — D-III en grupos reales (GAP)")
    codigo = r'''
words := ["abababcbcabcabac", "ababcbabcbabacbc", "abababcacabcbabc", "babcababcbcbabac", "ababcabcbabacbac"];
ToEl := function(w, a, b, c) local g, ch; g := One(a);
  for ch in w do if ch = 'a' then g := g*a; elif ch = 'b' then g := g*b; else g := g*c; fi; od; return g; end;
EsCiclo := function(w, a, b, c) local P, g, ch;
  g := One(a); P := [g];
  for ch in w do if ch = 'a' then g := g*a; elif ch = 'b' then g := g*b; else g := g*c; fi; Add(P, g); od;
  return P[Length(P)] = One(a) and Size(Set(P{[1..Length(w)]})) = Length(w); end;
res := [];
F := FreeGroup("a", "b", "c"); fa := F.1; fb := F.2; fc := F.3;
for m in [3..9] do for d in [3..8] do for eps in [1, -1] do for j in [0..m-1] do
  rels := [fa^2, fb^2, fc^2, (fa*fb)^m, fc*(fa*fb)*fc*(fa*fb)^(-eps), (fa*fc)^d*(fa*fb)^j];
  G := F / rels;
  if Size(G) > 1 and Size(G) < 5000 then
    hom := IsomorphismPermGroup(G); P := Image(hom);
    a := Image(hom, G.1); b := Image(hom, G.2); c := Image(hom, G.3);
    z := a*b; N := NormalClosure(P, Group(z));
    if Order(z) >= 3 and IsAbelian(N) and not a in N and not c in N then
      d2 := Order(Image(NaturalHomomorphismByNormalSubgroup(P, N), a*c)) ;
      w := c*z*c;
      if d2 >= 3 then
        if w = z then cas := 3; e := 1; elif w = z^-1 then cas := 3; e := -1; else cas := 2; e := 0; fi;
        if cas = 2 then idx := 5; elif e = 1 and Order(z) >= 4 then idx := 1; elif e = 1 then idx := 2;
        elif Order(z) >= 4 then idx := 3; else idx := 4; fi;
        Add(res, [m, d, eps, j, Size(P), Order(z), d2, cas, e, idx, EsCiclo(words[idx], a, b, c)]);
      fi;
    fi;
  fi;
od; od; od; od;
# caso 2 generico: z con conjugados que conmutan (modulo inducido), escindido y no escindido
for m in [3, 4, 5] do for d in [3, 4, 5] do for j in [0, 1] do
  conj := List([0..d], k -> (fa*fc)^k); conj := Concatenation(conj, List(conj, x -> x*fc));
  rels := [fa^2, fb^2, fc^2, (fa*fb)^m, (fa*fc)^d*(fa*fb)^j];
  for x in conj do Add(rels, Comm(fa*fb, x*(fa*fb)*x^-1)); od;
  G := F / rels;
  if Size(G) < 200000 then
    hom := IsomorphismPermGroup(G); P := Image(hom);
    a := Image(hom, G.1); b := Image(hom, G.2); c := Image(hom, G.3);
    z := a*b; N := NormalClosure(P, Group(z)); w := c*z*c;
    if Order(z) >= 3 and IsAbelian(N) and not a in N and not c in N and not w in [z, z^-1] then
      d2 := Order(Image(NaturalHomomorphismByNormalSubgroup(P, N), a*c));
      Add(res, [m, d, 0, j, Size(P), Order(z), d2, 2, 0, 5, EsCiclo(words[5], a, b, c)]);
    fi;
  fi;
od; od; od;
Print(res, "\n");
'''
    salida = ejecutar_gap(codigo, timeout=3000)
    txt = salida.strip().replace("\n", "").replace(" ", "")
    filas = json.loads(txt.replace("true", "1").replace("false", "0"))
    malos = [f for f in filas if f[-1] != 1]
    por = {}
    for f in filas:
        por[f[9]] = por.get(f[9], 0) + 1
    print(f"  {len(filas)} grupos con las hipotesis de D-III (z^2 != e); por palabra usada: {por}; "
          f"fallas: {len(malos)}")
    no_escindidos = sum(1 for f in filas if f[3] != 0)
    print(f"  (con (ac)^d = z^j, j != 0: {no_escindidos}; ordenes hasta {max(f[4] for f in filas)})")
    if malos:
        print("  FALLAS:", malos[:10])
    return not malos


# ------------------------------------------------------------------ PARTE C (A1-III)
def submodulos_F2C22():
    # elementos de F_2[C2^2] como mascaras de 4 bits sobre la base {1, b, c, bc}
    def mb(m):   # multiplicar por b: 1<->b, c<->bc
        r = 0
        for i, j in ((0, 1), (1, 0), (2, 3), (3, 2)):
            if m >> i & 1:
                r |= 1 << j
        return r

    def mc(m):
        r = 0
        for i, j in ((0, 2), (2, 0), (1, 3), (3, 1)):
            if m >> i & 1:
                r |= 1 << j
        return r

    subs = set()
    for gens in product(range(16), repeat=2):
        S = {0}
        cola = list(gens)
        while cola:
            x = cola.pop()
            if x in S:
                continue
            nuevos = {x ^ s for s in S}
            S |= nuevos
            for y in list(S):
                for z in (mb(y), mc(y)):
                    if z not in S:
                        cola.append(z)
        subs.add(frozenset(S))
    return mb, mc, sorted(subs, key=len)


def cociente(J, mb, mc):
    """A0 = F_2^4 / J con base de representantes; devuelve (n_elems, beta, gamma, a, reps)."""
    reps = {}
    for x in range(16):
        r = min(x ^ j for j in J)
        reps[x] = r
    clases = sorted(set(reps.values()))
    idx = {c: i for i, c in enumerate(clases)}
    beta = [idx[reps[mb(c)]] for c in clases]
    gamma = [idx[reps[mc(c)]] for c in clases]
    return len(clases), beta, gamma, idx[reps[1]], clases, idx, reps


def grupos_A1(dmax=8):
    mb, mc, subs = submodulos_F2C22()
    out = []
    for J in subs:
        n0, beta, gamma, a_i, clases, idx, reps = cociente(J, mb, mc)
        if n0 == 1:
            continue
        # A0 como F_2-espacio: codificamos elementos por su indice; suma via representantes
        suma = [[idx[reps[clases[i] ^ clases[j]]] for j in range(n0)] for i in range(n0)]
        fijos = [v for v in range(n0) if beta[v] == v and gamma[v] == v]
        for d in list(range(1, dmax + 1)):
            if d % 2 and any(beta[v] != gamma[v] for v in range(n0)):
                continue        # rho^d debe actuar trivialmente
            for j0 in fijos:
                out.append((J, n0, beta, gamma, a_i, suma, j0, d))
    return out


class KFinito:
    def __init__(self, n0, beta, gamma, a_i, suma, j0, d):
        self.n0, self.beta, self.gamma, self.suma, self.j0, self.d = n0, beta, gamma, suma, j0, d
        self.a_i = a_i
        # elementos (v, s, t0)
        self.elems = [(v, s, t) for v in range(n0) for s in (1, -1) for t in range(d)]
        self.id = {e: i for i, e in enumerate(self.elems)}

    def act(self, s, t, v):
        if s == -1:
            v = self.beta[v]
        if t % 2:
            v = self.beta[self.gamma[v]]
        return v

    def mul(self, x, y):
        v1, s1, t1 = x
        v2, s2, t2 = y
        v = self.suma[v1][self.act(s1, t1, v2)]
        s, t = s1 * s2, s1 * t2 + t1
        q, t0 = divmod(t, self.d)
        if q % 2:
            v = self.suma[v][self.j0]
        return (v, s, t0)

    def gens(self):
        return {"a": (self.a_i, 1, 0), "b": (0, -1, 0), "c": (0, -1, 1 % self.d)}


def cayley(K):
    g = K.gens()
    n = len(K.elems)
    trans = [{s: K.id[K.mul(e, g[s])] for s in "abc"} for e in K.elems]
    return n, trans


def generado_y_metabeliano(K):
    n, trans = cayley(K)
    # conexo
    vis = {0}
    cola = deque([0])
    while cola:
        u = cola.popleft()
        for s in "abc":
            w = trans[u][s]
            if w not in vis:
                vis.add(w)
                cola.append(w)
    if len(vis) != n:
        return None
    E = K.elems
    e0 = K.id[(0, 1, 0)]

    def inv(x):
        for y in E:
            if K.mul(x, y) == (0, 1, 0):
                return y

    invs = {x: inv(x) for x in E}

    def conm(x, y):
        return K.mul(K.mul(invs[x], invs[y]), K.mul(x, y))
    # K' = subgrupo generado por conmutadores
    C = {conm(x, y) for x in E for y in E}
    Kp = set(C) | {(0, 1, 0)}
    cola = list(Kp)
    while cola:
        x = cola.pop()
        for y in list(C):
            z = K.mul(x, y)
            if z not in Kp:
                Kp.add(z)
                cola.append(z)
    abel_Kp = all(K.mul(x, y) == K.mul(y, x) for x in Kp for y in Kp)
    return {"n": n, "trans": trans, "Kp": Kp, "metab": abel_Kp, "abel": len(Kp) == 1, "inv": invs}


def ciclos_por_e(trans, L):
    """Ciclos simples de largo L que pasan por 0, como tuplas de vertices (sin repetir orientacion)."""
    res = set()
    camino = [0]
    en = {0}

    def dfs(u, prof):
        for s in "abc":
            w = trans[u][s]
            if prof == L - 1:
                if w == 0 and L >= 3:
                    c = tuple(camino)
                    key = min(c[1], c[-1])
                    if c[1] < c[-1]:
                        res.add(c)
                continue
            if w in en:
                continue
            camino.append(w)
            en.add(w)
            dfs(w, prof + 1)
            camino.pop()
            en.discard(w)
    dfs(0, 0)
    return res


def ciclos_por(trans, v, L, prohibidos):
    """Algun ciclo simple de largo L por v que evite 'prohibidos' (devuelve su conjunto de vertices o None)."""
    camino = [v]
    en = {v}

    def dfs(u, prof):
        for s in "abc":
            w = trans[u][s]
            if prof == L - 1:
                if w == v:
                    return set(camino)
                continue
            if w in en or w in prohibidos:
                continue
            camino.append(w)
            en.add(w)
            r = dfs(w, prof + 1)
            if r:
                return r
            camino.pop()
            en.discard(w)
        return None
    return dfs(v, 0)


def buscar_U3(trans):
    """Ventana U3 con Q1 por el vertice 0."""
    for Q1 in ciclos_por_e(trans, 4):
        sQ1 = set(Q1)
        ext = []
        for i, v in enumerate(Q1):
            vec = [trans[v][s] for s in "abc"]
            fuera = [w for w in vec if w not in sQ1]
            if len(fuera) != 1:
                break
            ext.append(fuera[0])
        else:
            if len(set(ext)) != 4:
                continue
            ok = True
            usados = sQ1 | set(ext)
            for i, j in ((0, 2), (1, 3)):
                comunes = ({trans[ext[i]][s] for s in "abc"} & {trans[ext[j]][s] for s in "abc"}) - usados
                if len(comunes) < 2:
                    ok = False
                    break
                comunes = sorted(comunes)[:2]
                usados |= set(comunes)
            if ok and len(usados) == 12:
                return True
    return False


def buscar_esposas(trans, cota=64):
    """Esposas (C_L1, B_b, C_L2) del Lema I' con 2(L1 + L2 + 2b) <= cota y C_L1 por 0."""
    opciones = []
    for L1 in (4, 8, 16):
        for L2 in (4, 8, 16):
            if L2 < L1:
                continue
            for b in range(1, 30):
                s = L1 + L2 + 2 * b
                if s & (s - 1) == 0 and 2 * s <= cota:
                    opciones.append((2 * s, L1, L2, b))
    opciones.sort()
    for cota_o, L1, L2, b in opciones:
        for C1 in ciclos_por_e(trans, L1):
            s1 = set(C1)
            for v1 in C1:
                # caminos simples de largo b desde v1 que salen de C1
                pila = [(v1, [v1])]
                while pila:
                    u, cam = pila.pop()
                    if len(cam) == b + 1:
                        prohib = s1 | set(cam[:-1])
                        if ciclos_por(trans, cam[-1], L2, prohib):
                            return (L1, L2, b, cota_o)
                        continue
                    for s in "abc":
                        w = trans[u][s]
                        if w in s1 or w in cam:
                            continue
                        pila.append((w, cam + [w]))
    return None


def parte_C(dmax=8):
    print("PARTE C — A1-III: K = <a,b,c> metabeliano, a en K', K/<<a>> = D_d")
    X16 = json.load(open(os.path.join(RAIZ, "data", "cert_dl3_III_X16_A1.json"), encoding="utf-8"))
    tX = {int(u): v for u, v in X16["trans"].items()}
    vistos = set()
    tabla = []
    for (J, n0, beta, gamma, a_i, suma, j0, d) in grupos_A1(dmax):
        K = KFinito(n0, beta, gamma, a_i, suma, j0, d)
        info = generado_y_metabeliano(K)
        if info is None or not info["metab"] or info["abel"]:
            continue
        g = K.gens()
        if K.mul(g["a"], g["a"]) != (0, 1, 0):
            continue
        a_en_Kp = g["a"] in info["Kp"]
        if not a_en_Kp:
            continue
        trans = info["trans"]
        # Cay(K) simple: a, b, c distintos y no triviales
        if len({K.id[g[s]] for s in "abc"} | {K.id[(0, 1, 0)]}) != 4:
            continue
        a_central = all(K.mul(g["a"], x) == K.mul(x, g["a"]) for x in K.elems)
        bab = K.mul(K.mul(g["b"], g["a"]), g["b"]) == g["a"]
        cac = K.mul(K.mul(g["c"], g["a"]), g["c"]) == g["a"]
        firma = (info["n"], tuple(sorted(tuple(sorted(r.values())) for r in trans)), d, n0, j0, a_central, bab, cac)
        caso = "1" if a_central else ("2a" if (bab or cac) else "2b")
        u3 = buscar_U3(trans)
        esp = None if u3 else buscar_esposas(trans, 64)
        esX16 = esM8 = False
        if not u3 and not esp:
            esX16 = isomorfo_etiquetado(trans, tX)
            esM8 = es_M8(trans)
        tabla.append((d, n0, j0, info["n"], caso, u3, esp, esX16, esM8))
    resumen = {}
    malos = []
    for d, n0, j0, n, caso, u3, esp, esX16, esM8 in tabla:
        k = (caso, d)
        r = "U3" if u3 else (f"esposas{esp[:3]}<={esp[3]}" if esp else (
            "X16" if esX16 else ("M8 (cert_Y_M8: todo cubrimiento abeliano, <=16)" if esM8 else "NADA")))
        resumen.setdefault(k, {}).setdefault(r, 0)
        resumen[k][r] += 1
        if r == "NADA":
            malos.append((d, n0, j0, n, caso))
    for k in sorted(resumen):
        print(f"  caso {k[0]:2s} d={k[1]}: {resumen[k]}")
    print(f"  total {len(tabla)} pares (K, a, b, c); sin testigo: {len(malos)} {malos[:5]}")
    return not malos


def es_M8(trans):
    """Cay(K) isomorfo (como grafo) a la escalera de Mobius M_8 de data/cert_Y_M8.json."""
    from itertools import permutations
    if len(trans) != 8:
        return False
    Y = json.load(open(os.path.join(RAIZ, "data", "cert_Y_M8.json"), encoding="utf-8"))["graph"]
    EY = {frozenset(e) for e in Y["edges"]}
    EK = {frozenset((u, trans[u][s])) for u in range(8) for s in "abc"}
    if len(EK) != 12:
        return False
    return any({frozenset((p[u], p[w])) for u, w in map(tuple, EK)} == EY for p in permutations(range(8)))


def isomorfo_etiquetado(trans, tX):
    """Cay(K) ~ X16 como grafos etiquetados, salvo permutacion de las letras."""
    from itertools import permutations
    n = len(trans)
    if n != len(tX):
        return False
    for perm in permutations("abc"):
        pi = dict(zip("abc", perm))
        f = {0: 0}
        cola = deque([0])
        ok = True
        while cola and ok:
            u = cola.popleft()
            for s in "abc":
                w, w2 = trans[u][s], tX[f[u]][pi[s]]
                if w in f:
                    if f[w] != w2:
                        ok = False
                        break
                else:
                    f[w] = w2
                    cola.append(w)
        if ok and len(set(f.values())) == n:
            return True
    return False


if __name__ == "__main__":
    partes = sys.argv[1:] or ["A", "B", "C"]
    ok = True
    if "A" in partes:
        ok &= parte_A()
    if "C" in partes:
        ok &= parte_C()
    if "B" in partes:
        ok &= parte_B()
    print("TODO OK" if ok else "HAY FALLAS")
