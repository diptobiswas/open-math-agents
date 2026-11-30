"""Rebuild the certificate from source using the pinned formal-conjectures checkout."""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
OMA_PIN = "088c0aacb2f778d8dad319f454b785e4f8222106"
parser = argparse.ArgumentParser()
parser.add_argument("checkout", type=Path, help="formal-conjectures checkout with its Mathlib cache")
args = parser.parse_args()
fc = args.checkout.resolve()
def output(argv, cwd):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()
if output(["git", "rev-parse", "HEAD"], fc) != PIN:
    raise SystemExit("The formal-conjectures checkout must be at " + PIN)
env = os.environ.copy()
lake_path = output(["lake", "env", "printenv", "LEAN_PATH"], fc)
lean = output(["lake", "env", "which", "lean"], fc)
# Full paths are needed because Lake may return paths relative to its checkout.
paths = [str((fc / p).resolve()) for p in lake_path.split(os.pathsep) if p]
sources = {p.stem:p for p in (HERE / "lean").glob("*.lean")}
external_paths = {}
for name in output(["git","ls-tree","-r","--name-only",OMA_PIN,"reductions"],REPO).splitlines():
    if Path(name).name.startswith("Erdos1052."):
        external_paths["OMAReductions.R_"+re.sub(r"[^A-Za-z0-9]","_",Path(name).stem)] = name

with tempfile.TemporaryDirectory(prefix="erdos1052-") as scratch:
    work = Path(scratch)
    env["LEAN_PATH"] = os.pathsep.join([str(work),*paths])
    built = set()
    def compile_module(name):
        if name in built or name.startswith("Mathlib") or name.startswith("FormalConjectures"):
            return
        target = work.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        if name in external_paths:
            src = target.with_suffix(".lean")
            data = subprocess.check_output(["git","show",OMA_PIN+":"+external_paths[name]],cwd=REPO)
            src.write_bytes(data)
            root = work
        else:
            src = sources[name]
            root = src.parent
        for dep in re.findall(r"^import\s+(\S+)", src.read_text(), re.MULTILINE):
            compile_module(dep)
        print("Checking",name,flush=True)
        result=subprocess.run([lean,"-j","1","-R",str(root),"-o",str(target),str(src)],
                              cwd=fc,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode or "sorryAx" in result.stdout:
            raise SystemExit(result.stdout)
        if name in ("CofactorTwoExceptionalShifts","ResidualA15"):
            print(result.stdout,flush=True)
        built.add(name)
    subprocess.run(["lake","build","FormalConjectures.ErdosProblems.«1052»"],cwd=fc,check=True)
    compile_module("CofactorTwoExceptionalShifts")
    # Include each small binary-exponent case used by the computation.
    for name in sorted(n for n in sources if n.startswith("ResidualA") and n[9:].isdigit()):
        compile_module(name)
    print("Modules checked",len(built))
