"""
navigate_two_level_it.py — Navigates the two-level trees of DL3-IT (including the window W_lad(9)) in actual groups, checking each
cycle by multiplying in G_1.
"""
import json
import os
import random
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402
import verify_two_level as V  # noqa: E402
import navigate_two_level_iii as N3  # noqa: E402
from gap_tools import ejecutar_gap  # noqa: E402

RAIZ = V.RAIZ
INV = {"x": "X", "X": "x", "t": "t"}
pmul, pinv = N3.pmul, N3.pinv


def inv_palabra(w):
    return "".join(INV[s] for s in reversed(w))


class KIT:
    def __init__(self, x, t):
        self.g = {"x": x, "X": pinv(x), "t": t}
        n = len(x)
        self.e = tuple(range(n))
        E = {self.e}
        cola = [self.e]
        while cola:
            a = cola.pop()
            for s in "xXt":
                b = pmul(a, self.g[s])
                if b not in E:
                    E.add(b)
                    cola.append(b)
        self.E = sorted(E)
        self.idx = {a: i for i, a in enumerate(self.E)}
        conm = {pmul(pmul(pinv(a), pinv(b)), pmul(a, b)) for a in self.E for b in self.E}
        Kp = {self.e} | conm
        cola = list(Kp)
        while cola:
            a = cola.pop()
            for b in conm:
                c = pmul(a, b)
                if c not in Kp:
                    Kp.add(c)
                    cola.append(c)
        self.Kp = Kp

    def ev(self, w, a=None):
        a = self.e if a is None else a
        for s in w:
            a = pmul(a, self.g[s])
        return a

    def base(self):
        """Tipo de Y = Cay(K/K', {x, X, t}) -> ('theta3' | 'C4(2,1)' | 'M<d>' | 'P<d>', d)."""
        def clase(a):
            return min(pmul(a, k) for k in self.Kp)
        e = clase(self.e)
        if clase(self.g["x"]) == e or clase(self.g["t"]) == e:
            return None, None
        d, a = 1, self.g["x"]
        while clase(a) != e:
            a = pmul(a, self.g["x"])
            d += 1
        ct = clase(self.g["t"])
        if d == 2:
            return ("theta3" if clase(self.g["x"]) == ct else "C4(2,1)"), 2
        pot = [clase(self.ev("x" * k)) for k in range(d)]
        if ct in pot:
            assert pot.index(ct) == d // 2
            return f"M{d}", d
        return f"P{d}", d


class G1IT(N3.G1Regular):
    def __init__(self, K, p, rng):
        self.K, self.p = K, p
        n = len(K.E)
        self.n = n
        self.perm = {}
        for k in K.E:
            kinv = pinv(k)
            self.perm[k] = [K.idx[pmul(kinv, K.E[i])] for i in range(n)]
        vx = tuple(rng.randrange(p) for _ in range(n))
        u = tuple(rng.randrange(p) for _ in range(n))
        su = self.act(K.g["t"], u)
        vt = tuple((a - b) % p for a, b in zip(u, su))
        gx = (vx, K.g["x"])
        kxi = K.g["X"]
        gX = (tuple((-a) % p for a in self.act(kxi, vx)), kxi)
        self.gens = {"x": gx, "X": gX, "t": (vt, K.g["t"])}
        assert self.mul(gx, gX) == self.e() and self.mul(self.gens["t"], self.gens["t"]) == self.e()


def lema_I(G1, w1, B, w2):
    e = G1.e()
    a = G1.ev(w1)
    c = G1.ev(B + w2 + inv_palabra(B))
    if a == e:
        return w1
    if c == e:
        return w2
    if a == c:
        return w1 + B + inv_palabra(w2) + inv_palabra(B)
    if G1.mul(a, c) == e:
        return w1 + B + w2 + inv_palabra(B)
    return w1 + B + w2 + inv_palabra(B) + inv_palabra(w1) + B + inv_palabra(w2) + inv_palabra(B)


def u3_en_K(K, nd):
    w1, se, q0, q2 = nd["w1"], nd["s_ext"], nd["q0_steps"], nd["q2_steps"]
    v = [K.ev(w1[:i]) for i in range(4)]
    if K.ev(w1) != K.e:
        return False
    ext = [K.ev(se[i], v[i]) for i in range(4)]
    verts = v + ext
    for (i, j), pasos in (((0, 2), q0), ((1, 3), q2)):
        for a, b in ((pasos[0], pasos[1]), (pasos[2], pasos[3])):
            if K.ev(a + b, ext[i]) != ext[j]:
                return False
            verts.append(K.ev(a, ext[i]))
    return len(set(verts)) == 12


def comprobar(K, G1, nd, modo):
    if modo == "handcuff":
        w = lema_I(G1, nd["w1"], nd["B"], nd["w2"])
        return "esposas", len(w), N3.es_ciclo_simple(G1, w)
    return "U3", 16, u3_en_K(K, nd)


def navegar_arbol(K, G1, base, cert):
    Gh, beta = base.G, base.beta
    imgs = [K.ev(c) for c in Gh.ciclos]
    L = N3.en_coords(Gh, N3.nucleo_abeliano(imgs, pmul, K.e, beta))
    assert base.invariante(L)
    tabla, res = cert
    M = ()
    while True:
        nd = tabla[M]
        if nd["kind"] == "finite_leaf":
            r = res[V.clave(L)]
            if r["mode"] in ("handcuff", "U3"):
                verts, _ = V.TESTIGOS[r["mode"]](Gh, r, L)
                _, falla = V.colisiones(verts, L)
                assert not falla
                k, lg, ok = comprobar(K, G1, r, r["mode"])
                return "hoja:" + k, lg, ok
            X = V.Nivel2(r, base=base, L=L)
            assert X.es_cayley
            imgs2 = [G1.ev(c) for c in X.G.ciclos]
            assert all(a[1] == K.e for a in imgs2)
            L2 = N3.en_coords(X.G, N3.nucleo_Fp([a[0] for a in imgs2], G1.p, X.G.beta))
            t2 = {V.hnf_json(n2["hnf"], X.beta): n2 for n2 in r["nodes"]}
            M2 = ()
            while True:
                n2 = t2[M2]
                pos = X.G.recorrer(0, n2["walk"])
                D, _ = V.colisiones(pos[:-1], M2)
                dL = [d for d in D if R.contiene(L2, d)]
                if not dL:
                    return "hoja:nivel2", len(n2["walk"]), N3.es_ciclo_simple(G1, n2["walk"])
                M2 = V.cerrar(M2, [dL[0]], X.mats, X.beta)
        verts, _ = V.TESTIGOS[nd["kind"]](Gh, nd, M)
        D, _ = V.colisiones(verts, M)
        dL = [d for d in D if R.contiene(L, d)]
        if not dL:
            return comprobar(K, G1, nd, nd["kind"])
        M = base.cierre(M, [dL[0]])


def navegar_ventana(K, G1, W):
    """W_lad(9): co-arista e_j = (j, 1) -x-> (j + 1, 1); su ciclo fundamental es x^j t x t x^-(j+1)."""
    k = int(W["k_squares"])
    imgs = [K.ev("x" * j + "t" + "x" + "t" + "X" * (j + 1)) for j in range(k)]
    LW = N3.nucleo_abeliano(imgs, pmul, K.e, k)
    tabla = {V.hnf_json(nd["hnf"], k): nd for nd in W["nodes"]}

    def traslados(d):
        sop = [i for i, a in enumerate(d) if a]
        out = []
        for sh in range(-min(sop), k - max(sop)):
            v = [0] * k
            for i in sop:
                v[i + sh] = d[i]
            out.append(tuple(v))
        return out
    # vertices de la ventana con sus clases (mismo modelo que el verificador)
    M = ()
    while True:
        nd = tabla[M]
        verts = recorrer_ventana(int(nd["u0"]), nd, k)
        D, _ = V.colisiones(verts, M)
        dL = [d for d in D if R.contiene(LW, d)]
        if not dL:
            w = lema_I(G1, nd["w1"], nd["B"], nd["w2"])
            return "ventana:esposas", len(w), N3.es_ciclo_simple(G1, w)
        M = R.hnf(list(M) + traslados(dL[0]), k)


def recorrer_ventana(u0, nd, k):
    cero = tuple([0] * k)

    def paso(u, h, s):
        j, r = divmod(u, 2)
        if s == "t":
            return 2 * j + (1 - r), h
        if s == "x":
            assert j + 1 <= k
            h2 = list(h)
            if r == 1:
                h2[j] += 1
            return 2 * (j + 1) + r, tuple(h2)
        assert j >= 1
        h2 = list(h)
        if r == 1:
            h2[j - 1] -= 1
        return 2 * (j - 1) + r, tuple(h2)

    def rec(u, w, h=cero):
        pos = [(u, h)]
        for s in w:
            u, h = paso(u, h, s)
            pos.append((u, h))
        return pos
    c1 = rec(u0, nd["w1"])
    pb = rec(u0, nd["B"])
    c2 = rec(pb[-1][0], nd["w2"], pb[-1][1])
    return c1[:-1] + pb[1:] + c2[1:-1]


def grupos(nmax, por_grupo):
    codigo = r'''
res := [];
for n in [6..NMAX] do for i in [1..NrSmallGroups(n)] do
  G := SmallGroup(n, i);
  if not IsAbelian(G) and IsAbelian(DerivedSubgroup(G)) and Length(AbelianInvariants(G)) <= 2 then
    P := Image(SmallerDegreePermutationRepresentation(Image(IsomorphismPermGroup(G))));
    der := DerivedSubgroup(P); deg := LargestMovedPoint(P);
    xs := Filtered(Elements(P), y -> Order(y) >= 3 and not y in der);
    ts := Filtered(Elements(P), y -> Order(y) = 2 and not y in der);
    pares := []; vistos := [];
    for x in xs do for t in ts do
      if Length(pares) < PORG and not [x, t] in vistos and Size(Group(x, t)) = n then
        Add(pares, [ListPerm(x, deg), ListPerm(t, deg)]); Add(vistos, [x^-1, t]);
      fi;
    od; od;
    if Length(pares) > 0 then Add(res, [n, i, pares]); fi;
  fi;
od; od;
Print(res, "\n");
'''.replace("NMAX", str(nmax)).replace("PORG", str(por_grupo))
    return json.loads(ejecutar_gap(codigo, timeout=7000).strip().replace("\n", "").replace(" ", ""))


def main(nmax=64, por_grupo=3, primos=(2, 3, 5), semilla=11):
    rng = random.Random(semilla)
    datos = grupos(nmax, por_grupo)
    print(f"  {len(datos)} grupos K de GAP", flush=True)
    certs = {}
    for nombre, tipo in V.CERTS_IT:
        C = json.load(open(os.path.join(RAIZ, "data", f"cert_dl3_IT_{nombre}.json"), encoding="utf-8"))
        b = V.Base(C["base"], tipo, "IT")
        certs[tipo] = (b, ({V.hnf_json(nd["hnf"], b.beta): nd for nd in C["level1_nodes"]},
                           C["finite_resolutions"]))
    W = json.load(open(os.path.join(RAIZ, "data", "cert_dl3_IT_Wlad9.json"), encoding="utf-8"))
    resumen, fallas, total = {}, [], 0
    for n, i, pares in datos:
        for x, t in pares:
            K = KIT(tuple(a - 1 for a in x), tuple(a - 1 for a in t))
            assert len(K.E) == n
            tipo, d = K.base()
            if tipo is None:
                continue
            for p in primos:
                G1 = G1IT(K, p, rng)
                try:
                    if tipo in certs:
                        r = navegar_arbol(K, G1, *certs[tipo])
                    elif (tipo[0] == "P" and d >= 10) or (tipo[0] == "M" and d >= 20):
                        r = navegar_ventana(K, G1, W)
                    else:
                        raise AssertionError(f"base sin certificado: {tipo}")
                except Exception as ex:  # noqa: BLE001
                    fallas.append((n, i, tipo, p, repr(ex)[:160]))
                    continue
                total += 1
                k = (tipo, r[0])
                resumen[k] = resumen.get(k, 0) + 1
                if not r[2]:
                    fallas.append((n, i, tipo, p, r))
    for k in sorted(resumen):
        print(f"  {k[0]:8s} {k[1]:18s} {resumen[k]}")
    print(f"  total {total} navegaciones; fallas: {len(fallas)}")
    for f in fallas[:10]:
        print("   FALLA", f)
    return not fallas


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 64)
