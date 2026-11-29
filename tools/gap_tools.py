"""
gap_tools.py — Helpers to run GAP non-interactively (SmallGroups library) and to build permutation groups from its
output.
GAP is found through, in this order: the environment variable GAP_EXECUTABLE, `gap` on the PATH, or
GAP_DIR (folder of the official Windows installer, which ships a Cygwin runtime).
"""
import json
import os
import shutil
import subprocess
import tempfile
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cayley_core as eg  # noqa: E402

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# GAP: environment variable GAP_EXECUTABLE, or `gap` on the PATH, or GAP_DIR = folder of the official
# Windows installer (which ships a Cygwin runtime).
GAP_DIR = os.environ.get("GAP_DIR", "")


def a_cygwin(ruta):
    ruta = os.path.abspath(ruta)
    return "/cygdrive/" + ruta[0].lower() + ruta[2:].replace("\\", "/")


def _comando_gap(script):
    exe = os.environ.get("GAP_EXECUTABLE") or shutil.which("gap")
    if exe:
        return [exe, "-q", "-b", script]
    bash = os.path.join(GAP_DIR, "runtime", "bin", "bash.exe") if GAP_DIR else ""
    if bash and os.path.exists(bash):
        # runtime/opt is a Cygwin link (invisible to Python): the version comes from the folder name,
        # e.g. GAP-4.16.1 -> /opt/gap-4.16.1
        gapdir = os.path.basename(os.path.normpath(GAP_DIR)).lower()
        return [bash, "--login", "-c", f"/opt/{gapdir}/gap -q -b {a_cygwin(script)} < /dev/null"]
    raise RuntimeError("GAP not found: set GAP_EXECUTABLE, put `gap` on the PATH, or set GAP_DIR "
                       "(official Windows installer)")


def ejecutar_gap(codigo, timeout=3600):
    """Runs GAP code non-interactively and returns its standard output."""
    fd, script = tempfile.mkstemp(prefix="gap_", suffix=".g")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(codigo + "\nQUIT;\n")
    try:
        r = subprocess.run(_comando_gap(script), capture_output=True, text=True, timeout=timeout,
                           stdin=subprocess.DEVNULL)
    finally:
        os.remove(script)
    if r.returncode != 0 or "Error" in r.stderr or "Error" in r.stdout:
        raise RuntimeError(f"GAP failed ({r.returncode}):\n{r.stdout[-2000:]}\n{r.stderr[-3000:]}")
    return r.stdout


def exportar(ordenes, archivo):
    g_script = a_cygwin(os.path.join(RAIZ, "tools", "exportar_grupos.g"))
    salida = ejecutar_gap(f'Read("{g_script}");\nPrint(ExportarGrupos({list(ordenes)}, "{a_cygwin(archivo)}"), "\\n");')
    return int(salida.strip().splitlines()[-1])


def grupo_desde_json(d):
    gens = [tuple(x - 1 for x in g) for g in d["gens"]]
    return eg.grupo_permutaciones(gens, f"SmallGroup({d['orden']},{d['id']}) = {d['nombre']}")


def revisar_grupo(G):
    """Para cada S' de tipo III/IT/XX que GENERA G: menor 2^k exacto (<= 32)."""
    stats = Counter()
    peores = []
    for tipo, S in eg.conjuntos_minimos(G):
        if G.tamano_subgrupo(S) != G.n:
            continue
        L, cert = eg.menor_ciclo_potencia_2(G, S, max_L=32)
        if cert is not None:
            assert eg.verificar_certificado(G, S, cert)
        stats[(tipo, L)] += 1
        if L is None or (isinstance(L, str)):
            peores.append((tipo, S, L))
    return stats, peores


def main(a, b, impares=False):
    t0 = time.time()
    etiqueta = f"{a}_{b}" + ("_impares" if impares else "")
    archivo = os.path.join(RAIZ, "data", f"grupos_O2trivial_{etiqueta}.jsonl")
    ordenes = [n for n in range(a, b + 1) if (n % 2 == 1) == impares]
    n_grupos = exportar(ordenes, archivo)
    tipo = "IMPARES" if impares else "pares"
    lineas = [f"# Verificacion de Cayley-EG: ordenes {tipo} {a}..{b} con O_2(H) = 1 (GAP SmallGroups)", ""]
    total_S = 0
    max_L = 0
    problemas = []
    with open(archivo, encoding="utf-8") as f:
        datos = [json.loads(l) for l in f if l.strip()]
    for d in datos:
        G = grupo_desde_json(d)
        assert G.n == d["orden"], (d, G.n)
        stats, peores = revisar_grupo(G)
        nS = sum(stats.values())
        total_S += nS
        Ls = [L for (_, L) in stats if isinstance(L, int)]
        m = max(Ls) if Ls else None
        if m:
            max_L = max(max_L, m)
        resumen = ", ".join(f"{t} L={L}: {c}" for (t, L), c in sorted(stats.items(), key=str))
        lineas.append(f"{G.nombre:<45} |G|={G.n:>4}  S generadores={nS:>6}  peor={m}   [{resumen}]")
        problemas += [(G.nombre, p) for p in peores]
    lineas.append("")
    lineas.append(f"Grupos revisados: {n_grupos}; conjuntos S' generadores: {total_S}; peor menor 2^k: {max_L}")
    lineas.append(f"SIN ciclo <= 32 (o busqueda abortada): {len(problemas)}")
    for p in problemas[:50]:
        lineas.append(f"   {p}")
    lineas.append(f"Tiempo: {time.time() - t0:.1f} s")
    texto = "\n".join(lineas)
    with open(os.path.join(RAIZ, "data", f"verificacion_ordenes_{etiqueta}.txt"), "w", encoding="utf-8") as f:
        f.write(texto + "\n")
    print(texto)


if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    a, b = (int(args[0]), int(args[1])) if len(args) == 2 else (2, 60)
    main(a, b, impares="--impares" in sys.argv)
