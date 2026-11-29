"""
audit_dl3_it.py — Checks of the hand-proved lemmas of DL3-IT.
Part A: A1-IT, case 2, handcuffs in the universal model F_2[X^+-1] x| Z.
Part B: the residual groups F_2[X]/(f) x| C_d with f(1) = 1.
Part C: D-IT in actual groups built with GAP.
"""
import json
import os
import sys
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_dl3_iii as A3  # noqa: E402  (busquedas de esposas / U3 sobre tablas 'trans')

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# ------------------------------------------------------------------ PARTE A
def mulU(a, b):
    """(p, k)(q, l) = (p + X^k q, k + l); p como frozenset de exponentes (F_2)."""
    p, k = a
    q, l = b
    return (p ^ frozenset(e + k for e in q), k + l)


LET_U = {"x": (frozenset(), 1), "X": (frozenset(), -1), "t": (frozenset([0]), 0)}


def recorrer_U(palabra, inicio=(frozenset(), 0)):
    P = [inicio]
    for s in palabra:
        P.append(mulU(P[-1], LET_U[s]))
    return P


def normalizar(poly):
    """X^-min * poly (quita la potencia de X)."""
    if not poly:
        return frozenset()
    m = min(poly)
    return frozenset(e - m for e in poly)


def parte_A():
    print("PARTE A — A1-IT caso 2, esposas para d >= 7 o d = inf, en U = F_2[X^+-1] x| Z")
    C1, B, C2 = "XtxtXtxt", "xxtXtxxx", "xtXtxtXt"
    p1 = recorrer_U(C1)
    pb = recorrer_U(B)
    p2 = recorrer_U(C2, pb[-1])
    cierra = p1[-1] == p1[0] and p2[-1] == p2[0]
    verts = p1[:-1] + pb[1:] + p2[1:-1]
    assert len(verts) == 8 + 8 + 7
    ks = sorted({v[1] for v in verts})
    difs = set()
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if verts[i][1] == verts[j][1]:
                difs.add(normalizar(verts[i][0] ^ verts[j][0]))
    permitidas = {frozenset([0]), frozenset([0, 1])}
    ok = cierra and difs <= permitidas and max(ks) - min(ks) + 1 <= 7
    print(f"  cierran C1 y C2: {cierra}; k usados {ks} (ancho {max(ks) - min(ks) + 1}); "
          f"diferencias en el mismo k (salvo X^j): {sorted(sorted(d) for d in difs)} -> {'OK' if ok else 'FALLA'}")
    print("  (1 = 0 en A0 daria A0 = 0; 1 + X = 0 daria xtx^-1 = t, K abeliano: ninguna es posible)")
    return ok


# ------------------------------------------------------------------ PARTE B
def pmod(a, f):
    """Resto de a modulo f en F_2[X] (enteros como mascaras de bits)."""
    df = f.bit_length() - 1
    while a and a.bit_length() - 1 >= df:
        a ^= f << (a.bit_length() - 1 - df)
    return a


def pmul2(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def divisores(n_poly):
    """Todos los divisores de n_poly en F_2[X] (fuerza bruta por grado)."""
    out = []
    for f in range(1, 1 << (n_poly.bit_length())):
        if pmod(n_poly, f) == 0:
            out.append(f)
    return out


class KIT:
    """K = F_2[X]/(f) x| C_d, x = (0, 1), t = (1, 0)."""

    def __init__(self, f, d):
        self.f, self.d = f, d
        self.deg = f.bit_length() - 1
        self.elems = [(v, k) for v in range(1 << self.deg) for k in range(d)]
        self.id = {e: i for i, e in enumerate(self.elems)}
        self.Xpow = [pmod(1 << k, f) for k in range(d)]

    def mul(self, a, b):
        v, k = a
        w, l = b
        return (v ^ pmod(pmul2(self.Xpow[k], w), self.f), (k + l) % self.d)

    def trans(self):
        g = {"x": (0, 1 % self.d), "X": (0, (-1) % self.d), "t": (1, 0)}
        return [{s: self.id[self.mul(e, g[s])] for s in "xXt"} for e in self.elems]


def trans_abc(tr):
    """Adapta una tabla de letras x, X, t al formato de busqueda (todas las letras)."""
    return [{"a": r["x"], "b": r["X"], "c": r["t"]} for r in tr]


def parte_B(dmax=12):
    print("PARTE B — A1-IT caso 2, residuos: K = F_2[X]/(f) x| C_d, f | X^d + 1, f(1) = 1")
    A4 = json.load(open(os.path.join(RAIZ, "data", "cert_dl3_IT_A4_A1.json"), encoding="utf-8"))
    tA4 = {int(u): v for u, v in A4["trans"].items()}
    ok = True
    for d in range(2, dmax + 1):
        Xd1 = (1 << d) | 1
        for f in divisores(Xd1):
            if f == 1 or bin(f).count("1") % 2 == 0:      # f(1) = numero de terminos mod 2
                continue
            K = KIT(f, d)
            tr = K.trans()
            n = len(tr)
            ta = trans_abc(tr)
            u3 = A3.buscar_U3(ta)
            esp = None if u3 else A3.buscar_esposas(ta, 64)
            esA4 = False
            if not u3 and not esp:
                esA4 = iso_etiquetado_IT(tr, tA4)
            r = "U3" if u3 else (f"esposas{esp}" if esp else ("A4 (cert Nivel 2)" if esA4 else "NADA"))
            if r == "NADA":
                ok = False
            print(f"  d = {d:2d}, f = {bin(f)[2:]:>10s}, |K| = {n:5d}: {r}")
    return ok


def iso_etiquetado_IT(tr, tB):
    from collections import deque
    n = len(tr)
    if n != len(tB):
        return False
    for perm in ({"x": "x", "X": "X", "t": "t"}, {"x": "X", "X": "x", "t": "t"}):
        f = {0: 0}
        cola = deque([0])
        bien = True
        while cola and bien:
            u = cola.popleft()
            for s in "xXt":
                w, w2 = tr[u][s], tB[f[u]][perm[s]]
                if w in f:
                    if f[w] != w2:
                        bien = False
                        break
                else:
                    f[w] = w2
                    cola.append(w)
        if bien and len(set(f.values())) == n:
            return True
    return False


# ------------------------------------------------------------------ PARTE C (GAP)
def parte_C():
    from gap_tools import ejecutar_gap
    print("PARTE C — D-IT en grupos reales (GAP)")
    codigo = r'''
W := "xxxxtxxtXXXXtXXt";
EsCiclo := function(w, x, t) local P, g, ch;
  g := One(x); P := [g];
  for ch in w do if ch = 'x' then g := g*x; elif ch = 'X' then g := g*x^-1; else g := g*t; fi; Add(P, g); od;
  return P[Length(P)] = One(x) and Size(Set(P{[1..Length(w)]})) = Length(w); end;
res := [];
F := FreeGroup("x", "t"); fx := F.1; ft := F.2;
for m in [3, 4, 5, 6] do for d in [3, 4, 5, 6] do for j in [0, 1] do
  conj := List([0..d], k -> (fx*ft)^k); conj := Concatenation(conj, List(conj, y -> y*ft));
  rels := [ft^2, fx^(2*m), (fx*ft)^d*fx^(2*j)];
  for y in conj do Add(rels, Comm(fx^2, y*fx^2*y^-1)); od;
  G := F / rels;
  if Size(G) < 300000 then
    hom := IsomorphismPermGroup(G); P := Image(hom);
    x := Image(hom, G.1); t := Image(hom, G.2);
    z := x^2; N := NormalClosure(P, Group(z)); w := t*z*t;
    if Order(x) >= 3 and Order(z) >= 3 and IsAbelian(N) and not x in N and not t in N and not w in [z, z^-1] then
      dd := Order(Image(NaturalHomomorphismByNormalSubgroup(P, N), x*t));
      if dd >= 3 then Add(res, [m, d, j, Size(P), Order(z), dd, EsCiclo(W, x, t)]); fi;
    fi;
  fi;
od; od; od;
Print(res, "\n");
'''
    salida = ejecutar_gap(codigo, timeout=3000)
    filas = json.loads(salida.strip().replace("\n", "").replace(" ", "").replace("true", "1").replace("false", "0"))
    malos = [f for f in filas if f[-1] != 1]
    print(f"  {len(filas)} grupos con las hipotesis del caso 2 de D-IT; ordenes hasta {max(f[3] for f in filas)}; "
          f"no escindidos (j = 1): {sum(1 for f in filas if f[2])}; fallas: {len(malos)}")
    return not malos


if __name__ == "__main__":
    partes = sys.argv[1:] or ["A", "B", "C"]
    ok = True
    if "A" in partes:
        ok &= parte_A()
    if "B" in partes:
        ok &= parte_B()
    if "C" in partes:
        ok &= parte_C()
    print("TODO OK" if ok else "HAY FALLAS")
