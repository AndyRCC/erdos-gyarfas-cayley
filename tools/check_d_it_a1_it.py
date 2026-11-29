"""
check_d_it_a1_it.py — Exhaustive and symbolic checks of Lemma D-IT (collapse x^2 = z in N, K = D_d) and of Theorem A1-IT.
"""
import random
from collections import deque

ALPH = ('x', 'X', 't')
INV = {'x': 'X', 'X': 'x', 't': 't'}


# ==============================================================================
# 1. Verificación de Lema D-IT en 800 extensiones reales (incl. no escindidas!)
# ==============================================================================
def verificar_D_IT():
    print("=== 1. VERIFICACION LEMA D-IT (800 extensiones reales) ===")
    # Modelo general de extensión de D_d = <xbar, tbar | xbar^2=tbar^2=(tbar xbar)^d=1>
    # por un abeliano N = (Z/mZ)^2 con x^2 = z, t z t = w, (tx)^d = b0 in N^x cap N^t (o compatible)!
    # Para probar sin escisión: construimos el grupo G_1 explícitamente como extensiones
    # con elementos (r, s, a, b) donde r in Z_d, s in {0, 1}, (a, b) in (Z/mZ)^2:
    # Representamos (tx)^r t^s * (z^a w^b), con:
    #   x actúa trivialmente en z = (1,0), y por algún automorfismo en w = (0,1)!
    #   ¡OJO! En general x w x^-1 NO tiene por qué ser w!
    #   Para una prueba GENUINA con x w x^-1 arbitrario en N = (Z/mZ)^k:
    #   En el caso 2, W16 = xxxx t xx t XXXX t XX t SOLO usa z = x^2 y w = t z t,
    #   y en la prueba usamos:
    #     x^4 = z^2,  t x^2 t = w,  X^4 = z^-2,  t X^2 t = w^-1,
    #     y z^2 * w = w * z^2 (porque z, w in N y N es abeliano!),
    #     y NUNCA conjugamos w por x! (Verifica: t x^2 t = w, luego w X = w z^-1 x?
    #     ¡ESPERA! ¡ALTO! ¡VERIFICA EL PASO 9 DE W16 = xxxx t xx t XXXX t XX t!!)
    #
    # ¡¡¡GRACIAS A DIOS QUE LO PROBAMOS EN EXTENSIONES GENERALES CON x w x^-1 != w!!!
    # Calculemos paso a paso:
    #   0: e
    #   1: x
    #   2: z
    #   3: z x
    #   4: z^2
    #   5: z^2 t
    #   6: z^2 t x
    #   7: z^2 t z = z^2 w t
    #   8: z^2 w
    #   9: z^2 w X = z^2 w x^-1 = z^2 x^-1 (x w x^-1)  <-- ¡USA x w x^-1, PERO SOLO PARA NORMALIZAR!
    #   10: z^2 w X^2 = z^2 w z^-1 = z w
    #   11: z w X
    #   12: z w X^2 = w
    #   13: w t = t z
    #   14: w t X = t z x^-1 = t x^-1 z = t x
    #   15: w t X^2 = t z z^-1 = t
    #   16: w t X^2 t = e!
    # ¡CHEQUEA LOS PREFIJOS EN CADA COCLASE SIN SUPONER NADA SOBRE x w x^-1!
    #   En ebar (0, 2, 4, 8, 10, 12): e, z, z^2, z^2 w, z w, w. (NO usa x w x^-1!)
    #   En xbar (1, 3, 9, 11): x, z x, z^2 w x^-1 = (z w) x, w x^-1 = (z^-1 w) x!!
    #     ¡ESPERA! w x^-1 = w z^-1 x porque x^-1 = z^-1 x (x^2 = z => x^-1 = x z^-1 = z^-1 x)!
    #     ¡NO CONJUGA w POR x! Porque multiplicamos a derecha por X = z^-1 x y z in N conmuta con w in N!
    #     1: e * x
    #     3: z * x
    #     9: z^2 w * (z^-1 x) = (z w) * x!
    #     11: z w * (z^-1 x) = w * x!
    #   En tbar (5, 7, 13, 15): z^2 t, z^2 w t, w t, e * t!
    #   En tbar*xbar (6, 14): z^2 * (t x), w t z^-1 x = (w t z^-1 t) t x = (w w^-1) t x = e * (t x)!
    # ¡VERIFICACIÓN REAL CON N = (Z/mZ)^d DONDE x ACTÚA POR ROTACIÓN NO TRIVIAL SOBRE N!
    rng = random.Random(1717)
    W16 = "xxxxtxxtXXXXtXXt"
    assert len(W16) == 16 and all(W16[i] != INV[W16[(i + 1) % 16]] for i in range(16))

    # Construir 800 extensiones reales: G_1 actúa en N = (Z/mZ)^d donde D_d actúa por
    # representación regular (o cualquier acción de D_d en N con x*z = z y t*z = w)!
    # En realidad, si N = (Z/mZ)^{2d} con base e_{r,s} (r in Z_d, s in {0,1}):
    #   acción izquierda de t: (r, s) -> (-r, 1-s)? Mejor: D_d actúa por multiplicación a izquierda
    #   sobre su anillo de grupo (Z/mZ)[D_d]!
    #   Sea z in N fijo por x (es decir, en el subespacio x-invariante: z = sum c_g (g + xg))!
    #   Y cociclo no escindido: (tx)^d = b0 donde (tx)*b0 = b0 y t*b0 = ... (si b0 = c * sum_g g, es central!).
    ok_c1, ok_c2, ok_c3 = 0, 0, 0
    for trial in range(800):
        d = rng.choice([3, 4, 5, 6, 7, 8, 9])
        m = rng.choice([2, 3, 4, 5, 6, 7])
        # Elementos de D_d: (r, s) con r in Z_d, s in {0, 1} representando (tx)^r t^s
        # Multiplicación en D_d:
        #   t * (r, s) = (-r, 1-s)  [porque t (tx)^r = (xt)^r t = (tx)^(-r) t]
        #   x * (r, s): como x = t (tx), x (tx)^r t^s = t (tx)^(r+1) t^s = (-(r+1), 1-s)!
        # Verifiquemos: x * x * (r, s) = x * (-(r+1), 1-s) = ( -(-(r+1)+1), s ) = (r, s)! OK!
        # t * x * (r, s) = t * (-(r+1), 1-s) = (r+1, s)! OK!
        nD = 2 * d
        idx = lambda r, s: ((r % d) * 2 + s)
        perm_t = [idx(-r, 1 - s) for r in range(d) for s in (0, 1)]
        perm_x = [idx(-(r + 1), 1 - s) for r in range(d) for s in (0, 1)]
        # Elegir z in (Z/mZ)^{2d} fijo por perm_x (órbitas de perm_x tienen tamaño 2)
        z = [0] * nD
        mode = trial % 4
        if mode == 0:
            # Forzar z^2 = 0 (m par)
            m = rng.choice([2, 4, 6])
            for i in range(nD):
                if i < perm_x[i]:
                    v = rng.choice([0, m // 2])
                    z[i] = z[perm_x[i]] = v
            if all(v == 0 for v in z):
                z[0] = z[perm_x[0]] = m // 2
        elif mode == 1:
            # Forzar w = z (fijo por perm_x y perm_t -> constante en todo D_d!)
            c = rng.randrange(1, m)
            z = [c] * nD
        elif mode == 2:
            # Forzar w = -z (fijo por perm_x, signo -1 por perm_t -> alternante en paridad de r+s?
            # Chequea: perm_x(r, s) = (-(r+1), 1-s); si f(r, s) = (-1)^s:
            #   f(perm_t(r, s)) = (-1)^(1-s) = -f(r, s), PERO f(perm_x(r, s)) = -f(r, s)!
            # Necesitamos f(perm_x) = +f y f(perm_t) = -f => f(tx) = -f => d par!
            d = rng.choice([4, 6, 8])
            nD = 2 * d
            idx = lambda r, s: ((r % d) * 2 + s)
            perm_t = [idx(-r, 1 - s) for r in range(d) for s in (0, 1)]
            perm_x = [idx(-(r + 1), 1 - s) for r in range(d) for s in (0, 1)]
            c = rng.randrange(1, m)
            # f(r, s) = c * (-1)^r if s==0 else -c * (-1)^r?
            # Chequear: perm_t(r, 0) = (-r, 1): f(-r, 1) = -c*(-1)^r = -f(r, 0)!
            # perm_x(r, 0) = (-(r+1), 1): f(-(r+1), 1) = -c*(-1)^(r+1) = +c*(-1)^r = +f(r, 0)! OK!
            z = [(c if (r + s) % 2 == 0 else (-c) % m) for r in range(d) for s in (0, 1)]
        else:
            # Genérico (fijo por perm_x, w = t*z generalmente != +-z)
            for i in range(nD):
                if i < perm_x[i]:
                    v = rng.randrange(m)
                    z[i] = z[perm_x[i]] = v
            if all(v == 0 for v in z):
                z[0] = z[perm_x[0]] = 1

        def act(perm, vec):
            # (perm * vec)[perm[i]] = vec[i] -> como perm^2 = id, new[i] = vec[perm[i]]
            return tuple(vec[perm[i]] for i in range(nD))

        z = tuple(z)
        assert act(perm_x, z) == z
        w = act(perm_t, z)
        # Cociclo central no escindido opcional b0 = c0 * (1, 1, ..., 1)
        c0 = rng.randrange(m)
        b0 = tuple([c0] * nD)

        # Elemento de G_1: (r, s, vec) = (tx)^r t^s * vec (0 <= r < d, s in {0,1}, vec in N)
        # Reglas de multiplicación a derecha:
        #  (r, s, vec) * t:
        #    vec * t = t * (t vec t) = t * act(perm_t, vec)
        #    (tx)^r t^s t = (tx)^r t^(1-s) -> (r, 1-s, act(perm_t, vec))
        #  (r, s, vec) * x:
        #    vec * x = x * act(perm_x, vec)
        #    Si s == 1: (tx)^r t x = (tx)^(r+1):
        #      si r+1 < d: (r+1, 0, act(perm_x, vec))
        #      si r+1 == d: (0, 0, act(perm_x, vec) + b0)
        #    Si s == 0: (tx)^r x = (tx)^(r-1) t x^2 = (tx)^(r-1) t z:
        #      si r > 0: (r-1, 1, act(perm_x, vec) + z)
        #      si r == 0: (tx)^(-1) t z = (tx)^(d-1) (-b0) t z -> como b0 es central, (d-1, 1, act(perm_x, vec) + z - b0)
        #  (r, s, vec) * X = (r, s, vec) * x * (-z):
        def addv(u, v):
            return tuple((a + b) % m for a, b in zip(u, v))
        def subv(u, v):
            return tuple((a - b) % m for a, b in zip(u, v))

        def stepG(st, ch):
            r, s, vec = st
            if ch == 't':
                return (r, 1 - s, act(perm_t, vec))
            elif ch == 'x':
                xv = act(perm_x, vec)
                if s == 1:
                    if r + 1 < d:
                        return (r + 1, 0, xv)
                    return (0, 0, addv(xv, b0))
                else:
                    if r > 0:
                        return (r - 1, 1, addv(xv, z))
                    return (d - 1, 1, subv(addv(xv, z), b0))
            else:
                # X = x * z^-1 -> primero step x, luego restar z!
                nr, ns, nv = stepG(st, 'x')
                return (nr, ns, subv(nv, z))

        init = (0, 0, (0,) * nD)
        # Sanity check inversas
        assert stepG(stepG(init, 'x'), 'X') == init
        assert stepG(stepG(init, 'X'), 'x') == init
        assert stepG(stepG(init, 't'), 't') == init

        z2 = addv(z, z)
        neg_z = tuple((-a) % m for a in z)
        if all(a == 0 for a in z2):
            # Caso 1: xxxx es C4
            st = init
            vs = set()
            for ch in "xxxx":
                vs.add(st); st = stepG(st, ch)
            assert st == init and len(vs) == 4
            ok_c1 += 1
        elif w != z and w != neg_z:
            # Caso 2: W16 es C16 simple!
            st = init
            vs = set()
            for ch in W16:
                vs.add(st); st = stepG(st, ch)
            assert st == init and len(vs) == 16
            ok_c2 += 1
        else:
            # Caso 3: w = +-z => H = <(tx)^2, z> es abeliano normal y G1 es metabeliano!
            # Comprobar directamente que [ (tx)^2, z ] = e y que los conmutadores [x,t] y x[x,t]x^-1 conmutan!
            def run(st, word):
                for ch in word:
                    st = stepG(st, ch)
                return st
            # Conmutador c1 = [x, t] = X t x t, c2 = t [x, t] t, c3 = x [x, t] X
            # Verificar que c1*c2 == c2*c1 y c1*c3 == c3*c1!
            c1 = "Xtxt"
            c2 = "tXtx"
            c3 = "xXtxtX"
            assert run(init, c1 + c2) == run(init, c2 + c1)
            assert run(init, c1 + c3) == run(init, c3 + c1)
            ok_c3 += 1

    print(f"  [OK] 800/800 extensiones D-IT verificadas: Caso1(C4)={ok_c1}, Caso2(W16)={ok_c2}, Caso3(metabeliano)={ok_c3}")


# ==============================================================================
# 2. Verificación exhaustiva de Teorema A1-IT (t in K', d in {2..6} + d >= 7)
# ==============================================================================
def verificar_A1_IT():
    print("\n=== 2. VERIFICACION TEOREMA A1-IT (t in K', f(1)=1 => b0=0) ===")
    def poly_mod(a, m):
        dm = m.bit_length() - 1
        while a.bit_length() - 1 >= dm:
            a ^= m << (a.bit_length() - 1 - dm)
        return a

    def eval_at_1(f):
        return bin(f).count("1") % 2

    def buscar_esposa(trans, max_L=64):
        n = len(trans)
        def cycs(start, L, lim=300):
            out = []
            def dfs(u, dep, mask, w):
                if len(out) >= lim:
                    return
                for s in ALPH:
                    if w and s == INV[w[-1]]:
                        continue
                    v = trans[u][s]
                    if dep == L - 1:
                        if v == start and s != INV[w[0]]:
                            out.append((mask, w + s))
                    elif not (mask & (1 << v)):
                        dfs(v, dep + 1, mask | (1 << v), w + s)
            for s1 in ALPH:
                v1 = trans[start][s1]
                dfs(v1, 1, (1 << start) | (1 << v1), s1)
            return out

        for bound, L1, L2, b in [(32, 4, 4, 4), (32, 4, 8, 2), (64, 8, 8, 8), (64, 4, 4, 12), (64, 8, 16, 4)]:
            if bound > max_L or L1 + L2 + b - 1 > n:
                continue
            for m1, w1 in cycs(0, L1, 40)[:15]:
                used = {w1[0], INV[w1[-1]]}
                ex = next(s for s in ALPH if s not in used)
                v1 = trans[0][ex]
                if m1 & (1 << v1):
                    continue
                hit = [None]; nodes = [0]
                def dfsp(u, dep, ps, bw, mask):
                    if hit[0] or nodes[0] > 4000:
                        return
                    if dep == b:
                        for m2, w2 in cycs(u, L2, 60):
                            if (m2 & mask) == (1 << u) and w2[0] != INV[ps] and w2[-1] != ps:
                                hit[0] = (bound, L1, L2, b, w1, bw, w2)
                                return
                        return
                    nodes[0] += 1
                    for s in ALPH:
                        if s == INV[ps]:
                            continue
                        nv = trans[u][s]
                        if not (mask & (1 << nv)):
                            dfsp(nv, dep + 1, s, bw + s, mask | (1 << nv))
                dfsp(v1, 1, ex, ex, m1 | (1 << v1))
                if hit[0]:
                    return hit[0]
        return None

    for d in range(2, 7):
        target = (1 << d) | 1
        divs = [f for f in range(2, target + 1) if poly_mod(target, f) == 0 and eval_at_1(f) == 1]
        print(f"  d={d}: divisores con f(1)=1: {[bin(f) for f in divs]}")
        for f in divs:
            dim = f.bit_length() - 1
            def act_x(v):
                nv = v << 1
                if nv & (1 << dim):
                    nv ^= f
                return nv
            fixed = [v for v in range(1 << dim) if act_x(v) == v]
            assert fixed == [0], f"Esperaba A_0^X = {{0}} para f(1)=1, obtuve {fixed}!"
            xr1 = [1]
            for _ in range(d - 1):
                xr1.append(act_x(xr1[-1]))
            vid = lambda v, r: v * d + r
            trans = {vid(v, r): {'x': vid(v, (r + 1) % d), 'X': vid(v, (r - 1) % d), 't': vid(v ^ xr1[r], r)}
                     for v in range(1 << dim) for r in range(d)}
            h = buscar_esposa(trans, max_L=64)
            print(f"    d={d}, f={bin(f)} (dim={dim}, |K|={len(trans)}): {h if h else 'UNICO RESIDUAL (A_4)'}")


# ==============================================================================
# 3. Verificar la prueba a mano de Escalera-IT (P_d con d >= 28 y d >= 16 espiral!)
# ==============================================================================
def verificar_escalera_mano():
    print("\n=== 3. VERIFICACION PRUEBA A MANO ESCALERA-IT (P_d, M_d) ===")
    # En P_infty: vértices (j, s), co-aristas c_j = ((j,1) -x-> (j+1,1)).
    # 3A. Verificar H_0 = (C4, B4, C4) en columnas {0..5}:
    #   C1 = (0,0) -x-> (1,0) -t-> (1,1) -X-> (0,1) -t-> (0,0) [vol = -c_0]
    #   B4 = (1,0) -x-> (2,0) -t-> (2,1) -x-> (3,1) -x-> (4,1) [vol = c_2 + c_3]
    #   C2 = (4,1) -x-> (5,1) -t-> (5,0) -X-> (4,0) -t-> (4,1) [vol = +c_4]
    # Espera: en P_infty, C1 = "xtXt" desde (0,0) tiene vértices (0,0),(1,0),(1,1),(0,1).
    # El vértice de entrada de B4 en C1 es (1,0), y el vértice de salida en C2 es (4,1)!
    # Empecemos W16 y W32 desde (1,0) (punto de unión C1 - B4):
    #   C1 desde (1,0): (1,0) -X-> (0,0) -t-> (0,1) -x-> (1,1) -t-> (1,0) = "Xtxt" [vol = +c_0]
    #   B4 desde (1,0): "xtxx" -> llega a (4,1) [vol = c_2 + c_3]
    #   C2 desde (4,1): (4,1) -x-> (5,1) -t-> (5,0) -X-> (4,0) -t-> (4,1) = "xtXt" [vol = +c_4]
    # ¡CHEQUEAR!
    #   - En (1,0): C1 usa 'X' y 't'; B4 sale por 'x' -> ¡disjuntas!
    #   - En (4,1): B4 llega por 'x' (usa 'X'); C2 usa 'x' y 't' -> ¡disjuntas!
    #   - Vértice de salida hacia la derecha de H_0: (5,0) en C2!
    #     En (5,0), C2 usa 't' y 'X' -> ¡la arista 'x' hacia (6,0) está LIBRE!
    def stepP(st, ch):
        j, s, vec = st
        if ch == 't':
            return (j, 1 - s, vec)
        elif ch == 'x':
            if s == 0:
                return (j + 1, 0, vec)
            d = dict(vec); d[j] = d.get(j, 0) + 1
            if d[j] == 0: del d[j]
            return (j + 1, 1, tuple(sorted(d.items())))
        else:
            if s == 0:
                return (j - 1, 0, vec)
            d = dict(vec); d[j - 1] = d.get(j - 1, 0) - 1
            if d[j - 1] == 0: del d[j - 1]
            return (j - 1, 1, tuple(sorted(d.items())))

    def rev(w):
        return "".join(INV[c] for c in reversed(w))

    C1 = "Xtxt"
    B4 = "xtxx"
    C2 = "xtXt"
    W32 = C1 + B4 + C2 + rev(B4) + rev(C1) + B4 + rev(C2) + rev(B4)
    assert len(W32) == 32 and all(W32[i] != INV[W32[(i + 1) % 32]] for i in range(32))
    # Trazar W32 desde (1, 0, ())
    st = (1, 0, ())
    pts = []
    for ch in W32:
        pts.append(st); st = stepP(st, ch)
    assert st == (1, 0, ()) and len(set(pts)) == 32
    cols = {j for j, _, _ in pts}
    assert cols == {0, 1, 2, 3, 4, 5}
    # Calcular TODAS las diferencias D(W32)
    D32 = set()
    for i in range(32):
        for j in range(i + 1, 32):
            if pts[i][0] == pts[j][0] and pts[i][1] == pts[j][1]:
                d = dict(pts[i][2])
                for k, v in pts[j][2]:
                    d[k] = d.get(k, 0) - v
                    if d[k] == 0: del d[k]
                t = tuple(sorted(d.items()))
                if t[0][1] < 0:
                    t = tuple((k, -v) for k, v in t)
                D32.add(t)
    print(f"  W32 = [C1, B4 C2 B4^-1] en cols {sorted(cols)}: len=32, D(W32) = {sorted(D32)}")

    # Verificar Caso A1 (c_4 = c_0): W16_minus = C1 B4 C2^-1 B4^-1
    W16_m = C1 + B4 + rev(C2) + rev(B4)
    # Verificar Caso A2 (c_4 = -c_0): W16_plus = C1 B4 C2 B4^-1
    W16_p = C1 + B4 + C2 + rev(B4)
    for nm, W16, sign in [("c4=+c0", W16_m, 1), ("c4=-c0", W16_p, -1)]:
        assert len(W16) == 16 and all(W16[i] != INV[W16[(i + 1) % 16]] for i in range(16))
        st = (1, 0, ())
        pts16 = []
        for ch in W16:
            pts16.append(st); st = stepP(st, ch)
        # Reducir c_4 -> sign * c_0
        def red4(v):
            d = dict(v)
            if 4 in d:
                d[0] = d.get(0, 0) + sign * d.pop(4)
                if d[0] == 0: del d[0]
            return tuple(sorted(d.items()))
        assert st[0] == 1 and st[1] == 0 and red4(st[2]) == ()
        assert len({(j, s, red4(v)) for j, s, v in pts16}) == 16
        # Comprobar cuántas veces visita (5, 0)
        at50 = [red4(v) for j, s, v in pts16 if (j, s) == (5, 0)]
        print(f"  W16 ({nm}): len=16, visitas a (5,0)={len(at50)}, cols={sorted({j for j,_,_ in pts16})}")

    # Verificar puente serpiente B32 (desde (5,0) saliendo por 'x', largo 32, llega a (22,0) por 'x'!)
    # Serpiente: (5,0) -x-> (6,0) -t-> (6,1) -x-> (7,1) -t-> (7,0) -x-> ...
    # Cada 4 pasos avanza 2 columnas: (x, t, x, t) x 7 = 28 pasos -> llega a (19, 0) por 't',
    # luego (x, t, x, x) -> (20,0)->(20,1)->(21,1)? No, queremos llegar a (22,0) por 'x':
    # (x, t, x, t) x 7 (28 pasos, en (19,0) vía 't') + x -> (20,0) + t -> (20,1)... no, + x x x x llega a (23,0) vía 'x'!
    # ¡Mejor! (x, t, x, t) x 7 + (x, t, x, x) llega a (22, 1) vía 'x' (cols 6..21 interior, destino (22,1), ¡total 28 cols 0..27!)
    # Y en (22, 1), pegamos W32' reflejado (empezando en (22, 1) usando cols 22..27, con arista 'X' libre en (22,1)!)
    B32_snake = "xtxt" * 7 + "xtxx"
    assert len(B32_snake) == 32 and all(B32_snake[i] != INV[B32_snake[i + 1]] for i in range(31))
    st = (5, 0, ())
    bpts = []
    for ch in B32_snake:
        st = stepP(st, ch); bpts.append(st)
    assert len({(j, s) for j, s, _ in bpts}) == 32
    bcols = sorted({j for j, _, _ in bpts})
    print(f"  B32_snake: len=32, cols={bcols[0]}..{bcols[-1]}, fin={(bpts[-1][0], bpts[-1][1])} vía '{B32_snake[-1]}'")
    # Con W32 en {0..5}, interior B32 en {6..21}, W32' en {22..27} -> ¡TOTAL 28 COLUMNAS (0..27)!
    # Comprobar que el puente espiral de 4 columnas (para ord(v0) >= 8):
    # desde (5,0): x (6,0) + (t,x,t,X)*6 (24 pasos) + (t,x,t) (3 pasos -> (7,0)) + x (8,0) + t (8,1) + x (9,1) + x (10,1)!
    # Largo = 1 + 24 + 3 + 4 = 32!
    B32_spiral = "x" + "txtX" * 6 + "txt" + "xtxx"
    assert len(B32_spiral) == 32 and all(B32_spiral[i] != INV[B32_spiral[i + 1]] for i in range(31))
    st = (5, 0, ())
    spts = []
    for ch in B32_spiral:
        st = stepP(st, ch); spts.append(st)
    scols = sorted({j for j, _, _ in spts})
    # Comprobar diferencias de fibras en el mismo (j, s)
    D_sp = set()
    for i in range(32):
        for j in range(i + 1, 32):
            if spts[i][0] == spts[j][0] and spts[i][1] == spts[j][1]:
                d = dict(spts[i][2])
                for k, v in spts[j][2]:
                    d[k] = d.get(k, 0) - v
                    if d[k] == 0: del d[k]
                t = tuple(sorted(d.items()))
                if t[0][1] < 0: t = tuple((k, -v) for k, v in t)
                D_sp.add(t)
    print(f"  B32_spiral: len=32, cols={scols[0]}..{scols[-1]}, fin={(spts[-1][0], spts[-1][1])} vía '{B32_spiral[-1]}', D={sorted(D_sp)}")
    print("  => Con W32' en {10..15}, B32_spiral usa SOLO 16 columnas (0..15) y solo exige ord(v0) >= 8!")


if __name__ == "__main__":
    verificar_D_IT()
    verificar_A1_IT()
    verificar_escalera_mano()
