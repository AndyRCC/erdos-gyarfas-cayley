"""
navigate_two_level_iii.py — Navigates the two-level trees of DL3-III in actual groups: K from SmallGroups, G_1 <= F_p[K] x| K, the
lattice L computed in the group, and the resulting cycle checked by multiplying in G_1.
Usage: python tools/navigate_two_level_iii.py [max order of K, default 48; the proofs use 64]
"""
import json
import os
import random
import sys
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lattices as R  # noqa: E402
import verify_two_level as V  # noqa: E402
from gap_tools import ejecutar_gap  # noqa: E402

RAIZ = V.RAIZ
CERT = {"theta3": "theta3", "C4(2,1)": "C421", "K4": "K4", "Q3": "Q3"}


# ------------------------------------------------------------------ grupos finitos como permutaciones
def pmul(p, q):          # primero p, luego q
    return tuple(q[i] for i in p)


def pinv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


class GrupoK:
    def __init__(self, gens):
        n = len(gens["a"])
        self.e = tuple(range(n))
        self.g = gens
        E = {self.e}
        cola = [self.e]
        while cola:
            x = cola.pop()
            for s in "abc":
                y = pmul(x, gens[s])
                if y not in E:
                    E.add(y)
                    cola.append(y)
        self.E = sorted(E)
        self.idx = {x: i for i, x in enumerate(self.E)}
        conm = {pmul(pmul(pinv(x), pinv(y)), pmul(x, y)) for x in self.E for y in self.E}
        Kp = {self.e} | conm
        cola = list(Kp)
        while cola:
            x = cola.pop()
            for y in conm:
                z = pmul(x, y)
                if z not in Kp:
                    Kp.add(z)
                    cola.append(z)
        self.Kp = Kp

    def ev(self, palabra, x=None):
        x = self.e if x is None else x
        for s in palabra:
            x = pmul(x, self.g[s])
        return x

    def tipo_Q(self):
        """Tipo de Q = K/K' segun las coincidencias de a, b, c modulo K'."""
        def clase(x):
            return min(pmul(x, k) for k in self.Kp)
        ca, cb, cc = (clase(self.g[s]) for s in "abc")
        if any(self.g[s] in self.Kp for s in "abc"):
            return None, None
        iguales = [ca == cb, ca == cc, cb == cc]
        if all(iguales):
            return "theta3", None
        if sum(iguales) == 1:
            # C4^(2,1) con a = b: renombrar para que el par igual sea (a, b)
            if ca == cb:
                return "C4(2,1)", "abc"
            if ca == cc:
                return "C4(2,1)", "acb"
            return "C4(2,1)", "bca"
        abc = clase(pmul(pmul(self.g["a"], self.g["b"]), self.g["c"]))
        if abc == clase(self.e):
            return "K4", None
        return "Q3", None


class G1Regular:
    """G1 = <(v_s, s)> en F_p[K] x| K; elementos (v, k) con v en F_p^|K| (tupla) y k en K."""

    def __init__(self, K, p, rng):
        self.K, self.p = K, p
        n = len(K.E)
        self.n = n
        # accion izquierda de K en F_p[K]: (k.w)[x] = w[k^-1 x]
        self.perm = {}
        for k in K.E:
            kinv = pinv(k)
            self.perm[k] = [K.idx[pmul(kinv, K.E[x])] for x in range(n)]   # indice de k^-1 x (accion izquierda)
        self.gens = {}
        for s in "abc":
            u = tuple(rng.randrange(p) for _ in range(n))
            su = self.act(K.g[s], u)
            v = tuple((x - y) % p for x, y in zip(u, su))
            self.gens[s] = (v, K.g[s])
            sq = self.mul(self.gens[s], self.gens[s])
            assert sq == self.e(), "levantamiento no involutivo"
        # control: asociatividad en elementos al azar (la accion debe ser izquierda)
        xs = [self.ev("".join(rng.choice("abc") for _ in range(7))) for _ in range(3)]
        assert self.mul(self.mul(xs[0], xs[1]), xs[2]) == self.mul(xs[0], self.mul(xs[1], xs[2]))

    def reetiquetar(self, mapa, K2):
        """Mismo grupo con g'_t = g_{mapa[t]}."""
        G = G1Regular.__new__(G1Regular)
        G.K, G.p, G.n, G.perm = K2, self.p, self.n, self.perm
        G.gens = {t: self.gens[mapa[t]] for t in "abc"}
        return G

    def act(self, k, w):
        # (k.w)[x] = w[k^-1 x]
        P = self.perm[k]
        return tuple(w[P[x]] for x in range(self.n))

    def e(self):
        return (tuple([0] * self.n), self.K.e)

    def mul(self, x, y):
        v1, k1 = x
        v2, k2 = y
        w = self.act(k1, v2)
        return (tuple((a + b) % self.p for a, b in zip(v1, w)), pmul(k1, k2))

    def ev(self, palabra, x=None):
        x = self.e() if x is None else x
        for s in palabra:
            x = self.mul(x, self.gens[s])
        return x


def es_ciclo_simple(G, palabra):
    x = G.e()
    vistos = {x}
    for i, s in enumerate(palabra):
        x = G.mul(x, G.gens[s])
        if i < len(palabra) - 1:
            if x in vistos:
                return False
            vistos.add(x)
    return x == G.e() and len(palabra) >= 3


# ------------------------------------------------------------------ reticulos desde el grupo
def nucleo_abeliano(imagenes, mul, e, beta):
    """ker(Z^beta -> A), e_j -> imagenes[j], A abeliano finito (metodo de relaciones de Schreier)."""
    vec = {e: tuple([0] * beta)}
    cola = deque([e])
    rel = []
    while cola:
        x = cola.popleft()
        for j, g in enumerate(imagenes):
            y = mul(x, g)
            v = list(vec[x])
            v[j] += 1
            v = tuple(v)
            if y in vec:
                rel.append(V.resta(v, vec[y]))
            else:
                vec[y] = v
                cola.append(y)
    return R.hnf(rel, beta)


def nucleo_Fp(imagenes, p, beta):
    """ker(Z^beta -> F_p^m), e_j -> imagenes[j]: p Z^beta + levantamiento del nucleo mod p."""
    m = len(imagenes[0])
    # filas = imagenes (beta x m); nucleo izquierdo mod p
    A = [list(r) + [int(i == j) for j in range(beta)] for i, r in enumerate(imagenes)]
    fila = 0
    for col in range(m):
        piv = next((r for r in range(fila, beta) if A[r][col] % p), None)
        if piv is None:
            continue
        A[fila], A[piv] = A[piv], A[fila]
        inv = pow(A[fila][col], -1, p)
        A[fila] = [(x * inv) % p for x in A[fila]]
        for r in range(beta):
            if r != fila and A[r][col] % p:
                f = A[r][col]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[fila])]
        fila += 1
    nucleo = [tuple(A[r][m:]) for r in range(fila, beta)]
    gens = nucleo + [tuple(p * int(i == j) for j in range(beta)) for i in range(beta)]
    return R.hnf(gens, beta)


def en_coords(Gh, Lciclos):
    """Pasa un reticulo expresado en la base de ciclos fundamentales propios a coordenadas phi."""
    return R.hnf([tuple(sum(Gh.P[i][j] * r[j] for j in range(Gh.beta)) for i in range(Gh.beta)) for r in Lciclos],
                 Gh.beta)


# ------------------------------------------------------------------ navegacion
def lema_I_palabra(G1, w1, B, w2):
    a = G1.ev(w1)
    Binv = "".join(reversed(B))
    c = G1.ev(B + w2 + Binv)
    e = G1.e()
    inv = lambda w: "".join(reversed(w))
    if a == e:
        return w1, "C1"
    if c == e:
        return w2, "C2"
    if a == c:
        return w1 + B + inv(w2) + Binv, "W+"
    if G1.mul(a, c) == e:
        return w1 + B + w2 + Binv, "W-"
    return w1 + B + w2 + Binv + inv(w1) + B + inv(w2) + Binv, "conm"


def navegar(K, G1, base_obj, cert, perm_letras=None):
    """Devuelve una descripcion de la hoja alcanzada y si el ciclo se comprobo en G1."""
    base = base_obj
    Gh = base.G
    beta = base.beta
    # Q-vertices -> clase en K via la palabra camino[u]
    imgs = [K.ev(c) for c in Gh.ciclos]
    assert all(x in K.Kp for x in imgs)
    L0 = nucleo_abeliano(imgs, pmul, K.e, beta)
    L = en_coords(Gh, L0)
    assert base.invariante(L)
    tabla = cert["tabla"]
    M = ()
    camino = 0
    while True:
        nd = tabla[M]
        if nd["kind"] == "finite_leaf":
            res = cert["res"][V.clave(L)]
            return resolver(K, G1, base, L, res, cert, "hoja") + (camino,)
        verts, cota = V.TESTIGOS[nd["kind"]](Gh, nd, M)
        D, _ = V.colisiones(verts, M)
        dL = [d for d in D if R.contiene(L, d)]
        if not dL:
            return comprobar_testigo(G1, nd, verts) + (camino,)
        M = base.cierre(M, [dL[0]])
        camino += 1


def comprobar_testigo(G1, nd, verts):
    if nd["kind"] == "handcuff" or nd.get("mode") == "handcuff":
        pal, caso = lema_I_palabra(G1, nd["w1"], nd["B"], nd["w2"])
        return ("esposas", caso, len(pal), es_ciclo_simple(G1, pal))
    # U3: busqueda exhaustiva de C4/C16 por la identidad en Cay(G1), restringida a la ventana
    ok, L = ciclo_C4_C16_ventana(G1, nd)
    return ("U3", "", L, ok)


def ciclo_C4_C16_ventana(G1, nd):
    """Ventana U3 construida MULTIPLICANDO en K: Q1 = w1, ext_i = v_i s_i, Q0 y Q2 por sus dos caminos de largo
    2. Se exige que los caminos cierren en ext_2 / ext_3 y que los 12 vertices sean distintos en K; el Lema U3
    (ver check_u3_random.py) da entonces un C4 o C16 en Cay(G1). Ademas se mira si ya hay un C4 en G1."""
    K = G1.K
    w1, se = nd["w1"], nd["s_ext"]
    q0, q2 = nd["q0_steps"], nd["q2_steps"]
    vK = [K.ev(w1[:i]) for i in range(4)]
    if K.ev(w1) != K.e:
        return False, None
    ext = [K.ev(se[i], vK[i]) for i in range(4)]
    verts = list(vK) + list(ext)
    for (i, j), pasos in (((0, 2), q0), ((1, 3), q2)):
        for x, y in ((pasos[0], pasos[1]), (pasos[2], pasos[3])):
            if K.ev(x + y, ext[i]) != ext[j]:
                return False, None
            verts.append(K.ev(x, ext[i]))
    if len(set(verts)) != 12:
        return False, None
    hayC4 = any(es_ciclo_simple(G1, w) for w in ("abab", "acac", "bcbc"))
    return True, (4 if hayC4 else 16)


def ciclo_por_identidad(G1, Lc):
    e = G1.e()
    pila = [(e, (e,), "")]
    while pila:
        x, cam, pal = pila.pop()
        for s in "abc":
            if pal and pal[-1] == s:
                continue
            y = G1.mul(x, G1.gens[s])
            if len(pal) + 1 == Lc:
                if y == e:
                    return pal + s
                continue
            if y in cam:
                continue
            pila.append((y, cam + (y,), pal + s))
    return None


def palabra_hasta(K, x):
    prev = {K.e: ""}
    cola = deque([K.e])
    while cola:
        u = cola.popleft()
        if u == x:
            return prev[u]
        for s in "abc":
            w = pmul(u, K.g[s])
            if w not in prev:
                prev[w] = prev[u] + s
                cola.append(w)
    return None


def resolver(K, G1, base, L, res, cert, donde):
    modo = res["mode"]
    if modo in ("handcuff", "U3"):
        verts, _ = V.TESTIGOS[modo](base.G, res, L)
        r = comprobar_testigo(G1, dict(res, kind=modo), verts)
        return (donde + ":" + r[0],) + r[1:]
    if modo == "s3_equiv":
        # reetiquetar: con g'_t = g_{pi^-1(t)} el reticulo pasa a ser P_pi L (= objetivo)
        from itertools import permutations
        objetivo = V.hnf_json(json.loads(res["target"]), base.beta)
        for perm, T in zip(permutations("abc"), base.S3):
            if R.hnf([V.aplicar(T, r) for r in L], base.beta) == objetivo:
                pi = dict(zip("abc", perm))
                pinv_ = {v: k for k, v in pi.items()}
                K2 = GrupoK({t: K.g[pinv_[t]] for t in "abc"})
                G2 = G1.reetiquetar({t: pinv_[t] for t in "abc"}, K2)
                r = resolver(K2, G2, base, objetivo, cert["res"][V.clave(objetivo)], cert, donde + ":s3")
                return r
        raise AssertionError("s3: sin permutacion")
    if modo == "Y_metabelian":
        # K = S_3, Cay(K) = K_{3,3}: buscar un ciclo 2^k (k <= 4) por la identidad en Cay(G1)
        for Lc in (4, 8, 16):
            w = ciclo_por_identidad(G1, Lc)
            if w:
                return (donde + ":K33", "", Lc, es_ciclo_simple(G1, w))
        return (donde + ":K33", "solo32?", 0, None)
    # Nivel 2
    X = V.Nivel2(res, base=base, L=L)
    assert X.es_cayley
    # identificar vertices de X con elementos de K: X se numera por BFS desde 0 con 'abc'; K igual
    Gx = X.G
    imgs = [G1.ev(c) for c in Gx.ciclos]
    assert all(x[1] == K.e for x in imgs)
    L2c = nucleo_Fp([x[0] for x in imgs], G1.p, Gx.beta)
    L2 = en_coords(Gx, L2c)
    assert all(R.contiene(L2, V.aplicar(T, r)) for T in X.mats for r in L2), "L2 no K-invariante"
    tabla = {V.hnf_json(nd["hnf"], X.beta): nd for nd in res["nodes"]}
    M2 = ()
    while True:
        nd = tabla[M2]
        pos = Gx.recorrer(0, nd["walk"])
        D, _ = V.colisiones(pos[:-1], M2)
        dL = [d for d in D if R.contiene(L2, d)]
        if not dL:
            return (donde + ":nivel2", res["name"], len(nd["walk"]), es_ciclo_simple(G1, nd["walk"]))
        M2 = V.cerrar(M2, [dL[0]], X.mats, X.beta)


# ------------------------------------------------------------------ datos de GAP
def grupos_K(nmax, por_grupo):
    codigo = r'''
res := [];
for n in [4..NMAX] do for i in [1..NrSmallGroups(n)] do
  G := SmallGroup(n, i); ai := AbelianInvariants(G);
  if not IsAbelian(G) and Length(ai) <= 3 and ForAll(ai, x -> x = 2) and IsAbelian(DerivedSubgroup(G)) then
    P := Image(SmallerDegreePermutationRepresentation(Image(IsomorphismPermGroup(G))));
    der := DerivedSubgroup(P);
    invs := Filtered(Elements(P), x -> Order(x) = 2 and not x in der);
    trip := []; deg := LargestMovedPoint(P);
    cuota := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]; intentos := ShallowCopy(cuota);
    for a in invs do for b in invs do for c in invs do
      if a < b and b < c then
        t := 1 + Number([a*b in der, a*c in der, b*c in der]) + 4 * Number([a*b*c in der]);
        if cuota[t] < PORG and intentos[t] < 300 then
          intentos[t] := intentos[t] + 1;
          if Size(Group(a, b, c)) = n then
            cuota[t] := cuota[t] + 1;
            Add(trip, [ListPerm(a, deg), ListPerm(b, deg), ListPerm(c, deg)]);
          fi;
        fi;
      fi;
    od; od; od;
    if Length(trip) > 0 then Add(res, [n, i, trip]); fi;
  fi;
od; od;
Print(res, "\n");
'''.replace("NMAX", str(nmax)).replace("PORG", str(por_grupo))
    out = ejecutar_gap(codigo, timeout=7000)
    return json.loads(out.strip().replace("\n", "").replace(" ", ""))


def cargar_cert(nombre, tipo):
    C = json.load(open(os.path.join(RAIZ, "data", f"cert_dl3_III_{nombre}.json"), encoding="utf-8"))
    base = V.Base(C["base"], tipo)
    tabla = {V.hnf_json(nd["hnf"], base.beta): nd for nd in C["level1_nodes"]}
    res = dict(C["finite_resolutions"])
    # resolver s3_equiv a su objetivo para la navegacion
    return base, {"tabla": tabla, "res": res}


def main(nmax=48, por_grupo=4, primos=(2, 3, 5), semilla=5):
    rng = random.Random(semilla)
    datos = grupos_K(nmax, por_grupo)
    print(f"  {len(datos)} grupos K de GAP", flush=True)
    certs = {t: cargar_cert(n, t) for t, n in CERT.items()}
    resumen, fallas, total = {}, [], 0
    for n, i, trip in datos:
        for a, b, c in trip:
            gens = {"a": tuple(x - 1 for x in a), "b": tuple(x - 1 for x in b), "c": tuple(x - 1 for x in c)}
            K = GrupoK(gens)
            assert len(K.E) == n
            tipo, ren = K.tipo_Q()
            if tipo is None:
                continue
            if ren:
                gens = {"a": gens[ren[0]], "b": gens[ren[1]], "c": gens[ren[2]]}
                K = GrupoK(gens)
            base, cert = certs[tipo]
            for p in primos:
                G1 = G1Regular(K, p, rng)
                try:
                    r = navegar(K, G1, base, cert)
                except Exception as ex:          # noqa: BLE001
                    fallas.append((n, i, tipo, p, repr(ex)[:200]))
                    continue
                total += 1
                clave = (tipo, r[0])
                resumen[clave] = resumen.get(clave, 0) + 1
                if r[3] is False:
                    fallas.append((n, i, tipo, p, r))
    for k in sorted(resumen):
        print(f"  {k[0]:8s} {k[1]:22s} {resumen[k]}")
    print(f"  total {total} navegaciones en {len(datos)} grupos K; fallas: {len(fallas)}")
    for f in fallas[:10]:
        print("   FALLA", f)
    return not fallas


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    main(nmax)
