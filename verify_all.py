"""
verify_all.py — re-runs every computational check of the three proofs in `proofs/`.

Usage:  python verify_all.py              (14 blocks, about 1–2 minutes)
        python verify_all.py --complete   (also the finite residuals of type XX, the intermediate ladders
                                           of type IT and the checks in actual groups built with GAP)
        python verify_all.py --quick      (smaller random samples)
        python verify_all.py -v           (show the output of every block)

Each block prints OK or FAIL. The mathematical arguments are in the proofs; here we check
(a) the lemmas by explicit certificates in concrete groups, (b) Theorem N (theta_3), (c) the tree
certificates of the 11 multigraphs of the list Y with two independent verifiers, (d) random coverings by
brute force, (e) the sharpness of the bound 32, (f) the certificates of Lemma S' (derived length 3, type
XX) and (g) the two-level certificates and the ladder window of the cubic types III and IT.
"""
import contextlib
import io
import json
import os
import sys
import time
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")
sys.path.insert(0, os.path.join(HERE, "tools"))

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")   # Windows console
except Exception:
    pass
QUICK = "--quick" in sys.argv
results = []


def block(name, fn):
    t0 = time.time()
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            fn()
        status = "OK"
    except Exception:
        status = "FAIL"
        buf.write(traceback.format_exc())
    dt = time.time() - t0
    results.append((name, status, dt))
    print(f"[{status:^5}] {name}  ({dt:.1f} s)", flush=True)
    if status != "OK" or "-v" in sys.argv:
        print("        " + buf.getvalue().replace("\n", "\n        "))


# ---------------------------------------------------------------- metabelian groups (proofs/01)

def elementary_lemmas():
    import check_lemma_d1 as r2
    import check_lemmas_g_h_i as r3
    import check_lemma_g2_and_sharpness as r6
    import test_cayley_core as t
    t.test_lema_A()
    t.test_regla_conmutador_XX()
    r2.chequeo_D1()
    r3.chequeo_G_H()
    r6.chequeo_G2()


def lifting_lemmas():
    import check_lemmas_g_h_i as r3
    import check_lemma_l2 as r4
    import cayley_core as eg
    from lemma_e import probar_lema_E
    G = eg.agl1(7, 3)
    st = probar_lema_E(G, [G.idx[tuple((z + 1) % 7 for z in range(7))]], "AGL(1,7)/C7", muestras=200)
    assert st, "no thetas found"
    r3.chequeo_I(muestras=120 if QUICK else 300)
    r4.main(muestras=300 if QUICK else 1500)


def theorem_n():
    import theorem_n_theta3 as th
    th.main()
    th.verificacion_cruzada(n_random=500 if QUICK else 3000)


def certificates_y():
    import verify_tree_certificates as V
    certificates = {
        "theta3": ["cert_Y_theta3.json"],
        "C4^(2,1)": ["cert_Y_C4_21_a.json", "cert_Y_C4_21_b.json"],
        "K4": ["cert_Y_M4.json", "cert_Y_K4.json"],
        "Q3": ["cert_Y_P4.json", "cert_Y_Q3.json"],
        "K5": ["cert_Y_K5.json"],
        "K2,2,2": ["cert_Y_K222.json"],
        "P3": ["cert_Y_P3.json"],
        "K3,3": ["cert_Y_K33.json"],
        "M8": ["cert_Y_M8.json"],
        "P5": ["cert_Y_P5.json"],
        "M10": ["cert_Y_M10.json"],
    }
    for Y, files in certificates.items():
        for f in files:
            name, st = V.verificar(os.path.join(DATA, f))
            print(f"   {Y:<9} {f:<24} OK  (longest cycle used: {st['max_largo']})")
    assert len(certificates) == 11


def certificates_y_sympy():
    import verify_tree_certificates_sympy as VS
    VS.verificar_todos(DATA)


def montecarlo():
    import montecarlo_y as mc
    mc.main(por_grafo=100 if QUICK else 400)


def sharpness_32():
    import check_lemma_g2_and_sharpness as r6
    assert r6.chequeo_32((5,)) == 5
    # explicit group of order 3750: Cay(G, {x, x^-1, t}) = Gamma_5, without C4/C8/C16
    import sharpness_3750 as g5
    g5.main()


# ---------------------------------------------------------------- derived length 3, type XX (proofs/02)

def block_c_and_k44():
    # figure-eight certificates of K5 and K_{2,2,2} (block C), with two independent verifiers
    import verify_block_c as F8
    F8.main()
    import verify_block_c_sympy as CS
    for name in ("cert_f8_K5.json", "cert_f8_K222.json"):
        with open(os.path.join(DATA, name), encoding="utf-8") as f:
            CS.independent_verify_bloqueC_cert(json.load(f))
    # K_{4,4} (non-cyclic quotient C4 x C2, commutator pruning)
    import verify_block_b_k44 as K44
    K44.main(muestras=60)


def multigraphs_xx():
    # N_2 (A2, d = 2), the 8 small bases of A3, U1_C7, U1_C8 and U2_C8
    import verify_multigraph_certificates as MG
    MG.main(cuantos=15)


def windows_xx():
    # 5 tori, 13 windows without wrap-around and the taxonomy of Z^2/H
    import verify_windows as VV
    VV.main()


def residuals_a1():
    # A1: finite residual modules (every d by the window argument, every b0)
    import residuals_a1 as BA
    BA.residuales_finitos()


def residuals_a2():
    # A2: prediction T2/T6/C4/D2 (d >= 5) and finite residuals (F5; 2-adic family with d in {3, 4})
    import residuals_a2 as A2
    A2.prueba_prediccion(muestras=500)
    A2.residual_F5()
    A2.residuales_d34()


# ---------------------------------------------------------------- derived length 3, types III and IT (proofs/03)

def dl3_iii_lemmas():
    # D-III in the universal group (cases 2 and 3) and A1-III: every K with a generator in K' (d <= 8)
    import audit_dl3_iii as A3
    assert A3.parte_A()
    assert A3.parte_C(dmax=8)


def dl3_iii_certificates():
    # the 5 two-level certificates of DL3-III (theta3, K4, Q3, C4^(2,1), X16)
    import verify_two_level as V2
    V2.main(None, "III")


def dl3_it_lemmas():
    # A1-IT: handcuffs for d >= 7 in the universal model and the residues d <= 9 (own search)
    import audit_dl3_it as AT
    assert AT.parte_A()
    assert AT.parte_B(dmax=9)


def dl3_it_small_certificates():
    # DL3-IT certificates of the 9 small bases, A4 and the window W_lad(9)
    import verify_two_level as V2
    V2.main(["theta3", "C421", "M4", "P3", "M6", "P4", "M8", "P5", "M10", "A4"], "IT")
    print(V2.verificar_ventana_escalera(os.path.join(DATA, "cert_dl3_IT_Wlad9.json")))


def dl3_it_ladders():
    import verify_two_level as V2
    V2.main(["M12", "M14", "M16", "M18", "P6", "P7", "P8", "P9"], "IT")


def dl3_gap():
    # D-III and D-IT in actual groups built with GAP (split and non-split)
    import audit_dl3_iii as A3
    import audit_dl3_it as AT
    assert A3.parte_B()
    assert AT.parte_C()


if __name__ == "__main__":
    print("Metabelian groups (proofs/01_metabelian.md)")
    block("Lemmas A, D1, G, G'', H in concrete groups (explicit certificates)", elementary_lemmas)
    block("Lifting lemmas E, I, L2 in actual coverings", lifting_lemmas)
    block("Theorem N (theta_3, every abelian covering) + cross-check", theorem_n)
    block("The 11 multigraphs of the list Y: tree certificates (verifier 1)", certificates_y)
    block("The 11 multigraphs of the list Y: tree certificates (verifier 2, SymPy)", certificates_y_sympy)
    block("Random abelian coverings by brute force (no lattices)", montecarlo)
    block("Sharpness: the covering Z^4/5Z^4 of K_{3,3} (metabelian of order 3750) needs 32", sharpness_32)
    print()
    print("Derived length 3, type XX (proofs/02_derived_length_3_type_XX.md)")
    block("Blocks C (K5, K_{2,2,2}) and B (K_{4,4}): figure-eight certificates, two verifiers", block_c_and_k44)
    block("Multigraphs N_2, small A3 bases (C4^(2,2), M_4,6,8^dbl, P_3..6^dbl), U1_C7, U1_C8 and U2_C8", multigraphs_xx)
    block("Tori, windows without wrap-around and taxonomy of Z^2/H (0 gaps)", windows_xx)
    print()
    print("Derived length 3, types III and IT (proofs/03_derived_length_3.md)")
    block("D-III (universal group) and A1-III (K with a generator in K')", dl3_iii_lemmas)
    block("DL3-III: 5 two-level certificates", dl3_iii_certificates)
    block("A1-IT: universal model (d >= 7) and residues d <= 9", dl3_it_lemmas)
    block("DL3-IT: 9 small bases, A4 and the window W_lad(9)", dl3_it_small_certificates)
    if "--complete" in sys.argv:
        print()
        print("Complete run")
        block("Type XX, block A1: finite residuals (every d, every b0)", residuals_a1)
        block("Type XX, block A2: prediction d >= 5 and finite residuals d in {3, 4}", residuals_a2)
        block("DL3-IT: ladders M12..M18 and P6..P9", dl3_it_ladders)
        block("D-III and D-IT in actual groups (GAP)", dl3_gap)
    failures = [r for r in results if r[1] != "OK"]
    print(f"\n{'ALL OK' if not failures else 'FAILURES'}: {len(results) - len(failures)}/{len(results)} blocks "
          f"in {sum(r[2] for r in results):.0f} s")
    sys.exit(1 if failures else 0)
