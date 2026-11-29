"""Check each theorem independently against pinned Lean modules, retaining its axiom report."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "oeis-a375522": ("disproof", "OMA.S_oeis_a375522.main"),
    "oeis-a229140": ("disproof", "OMA.S_oeis_a229140.main"),
    "oeis-a386538": ("disproof", "OMA.S_oeis_a386538.main"),
    "oeis-a386539": ("disproof", "OMA.S_oeis_a386539.main"),
    "oeis-a255401": ("disproof", "OMA.S_oeis_a255401.main"),
    "oeis-a098664": ("solution", "OMA.S_oeis_a098664.main"),
    "Arxiv.1609.08688.maximalLength_four": ("solution", "Arxiv.«1609.08688».maximalLength_four"),
    "Erdos359.erdos_359.variants.isGoodFor_1_low_values": ("solution", "Erdos359.erdos_359.variants.isGoodFor_1_low_values"),
    "Erdos1074.erdos_1074.variants.PillaiPrimes_init": ("solution", "Erdos1074.erdos_1074.variants.PillaiPrimes_init"),
    "Erdos1074.erdos_1074.variants.EHSNumbers_init": ("solution", "Erdos1074.erdos_1074.variants.EHSNumbers_init"),
}


def checked(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--output", type=Path, default=ROOT / "Evidence" / "lean.json")
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    lean_version = checked(["lean", "--version"], fc)
    if "version 4.33.1," not in lean_version or checked(["git", "rev-parse", "HEAD"], fc) != FORMAL_REV:
        raise SystemExit("Wrong toolchain or Formal Conjectures revision")
    if checked(["git", "rev-parse", "HEAD"], fc / ".lake/packages/mathlib") != MATHLIB_REV:
        raise SystemExit("Wrong mathlib revision")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "FormalConjectures", "FormalConjecturesForMathlib", "FormalConjecturesUtil"], cwd=fc, check=True)
    modules = ["FormalConjectures.OEIS.«69923»","FormalConjectures.ErdosProblems.«359»","FormalConjectures.ErdosProblems.«1074»","FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples","FormalConjecturesForMathlib.Data.Nat.Full"]
    subprocess.run(["lake", "build", *modules], cwd=fc, check=True)
    paths = checked(["lake", "env", "printenv", "LEAN_PATH"], fc).split(os.pathsep)
    with tempfile.TemporaryDirectory(prefix="proof-audit-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *[str((fc / p).resolve()) for p in paths if p]]))
        for source in sorted((ROOT / "Lean/OMAStatements").glob("*.lean")):
            dst = build / "OMAStatements" / source.name
            dst.parent.mkdir(exist_ok=True)
            shutil.copyfile(source, dst)
            subprocess.run(["lean", "-o", str(dst.with_suffix(".olean")), str(dst.relative_to(build))], cwd=build, env=env, check=True)

        def check(source):
            content = source.read_text()
            extra = ""
            required = None
            if source.parent.name == "Targets":
                direction, decl = TARGETS[source.stem]
                required = "OMA." + direction
                typ = "type_of% @_root_." + decl
                if direction == "disproof":
                    typ = "¬ (" + typ + ")"
                extra += f"\nexample : {typ} := @_root_.{required}\nset_option pp.fullNames true in\n#print axioms {required}\n"
            elif source.parent.name == "Full" and source.stem == "A375522":
                required = "A375522.disproof"
                extra += "\nexample : ¬ _root_.A375522.conjecture := @_root_.A375522.disproof\n"
                extra += "example : ((_root_.A375522.partialSum 42).den : ℤ) - (_root_.A375522.partialSum 42).num = 5 := @_root_.A375522.counterexample\n"
                extra += "#print axioms A375522.disproof\n#print axioms A375522.counterexample\n"
            elif source.parent.name == "Full" and source.stem == "A229140":
                required = "A229140.disproof"
                extra += "\nexample : ¬ _root_.A229140.conjecture := @_root_.A229140.disproof\n"
                extra += "example : _root_.A229140.IsLeastCoord 628 12 := @_root_.A229140.least_628\n"
                extra += "example : _root_.A229140.IsLeastCoord 673 12 := @_root_.A229140.least_673\n"
                extra += "#print axioms A229140.disproof\n"
            elif source.stem == "GapConstruction":
                extra += "\n#print axioms OMA.GapConstruction.arbitrarily_long_gaps\n"
            if "#print axioms" not in content + extra:
                raise ValueError("Missing explicit axiom audit in " + source.name)
            with tempfile.TemporaryDirectory(dir=build) as job:
                path = Path(job) / "Check.lean"
                path.write_text(content + "\n" + extra)
                proc = subprocess.run(["lean", str(path)], cwd=build, env=env, capture_output=True, text=True)
            log = proc.stdout + proc.stderr
            reports = {}
            for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
                reports[m[1]] = sorted({a.strip() for a in (m[2] or "").split(",") if a.strip()})
            ok = bool(reports) and proc.returncode == 0 and all(set(ax) <= ALLOWED for ax in reports.values())
            if required:
                ok = ok and required in reports
            ok = ok and "declaration uses 'sorry'" not in log
            record = dict(file=str(source.relative_to(ROOT)), sha256=hashlib.sha256(source.read_bytes()).hexdigest(), returncode=proc.returncode, passed=ok, axioms=reports)
            if not ok:
                record["diagnostic"] = log.replace(str(build),"<build>")[-5000:]
            print(("PASS " if ok else "FAIL ") + record["file"], flush=True)
            return record

        files = sorted((ROOT / "Lean/Targets").glob("*.lean")) + sorted((ROOT / "Lean/Full").rglob("*.lean")) + sorted((ROOT / "Lean/Partial").rglob("*.lean"))
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            records = list(pool.map(check, files))
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(dict(toolchain=lean_version, formal_conjectures=FORMAL_REV, mathlib=MATHLIB_REV, results=records),ensure_ascii=False,indent=2)+"\n")
    if not all(row["passed"] for row in records):
        raise SystemExit(1)

if __name__ == "__main__":
    main()

