"""Check the theorem interfaces, build their imports and audit the resulting proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

from check_axioms import read_log, validate
from check_source import scan_text

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCES = ROOT / "Lean"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def project_modules():
    modules = {"MainResults": ROOT / "MainResults.lean"}
    for path in sorted(SOURCES.rglob("*.lean")):
        name = ".".join(path.relative_to(SOURCES).with_suffix("").parts)
        require(name not in modules, f"Duplicate module {name}")
        modules[name] = path
    visited = set()

    def visit(name, chain):
        require(name not in chain, f"Import cycle at {name}")
        if name in visited:
            return
        require(name in modules, f"Missing project module {name}")
        for dep in re.findall(r"^import\s+([\w.]+)", read(modules[name]), re.M):
            if dep.split(".")[0] not in ("Mathlib", "Lean", "Std", "Init"):
                visit(dep, chain + (name,))
        visited.add(name)

    visit("MainResults", ())
    require(visited == set(modules), f"Unreachable modules: {sorted(modules.keys() - visited)}")
    return modules


def preflight():
    modules = project_modules()
    files = [*modules.values(), ROOT / "CoreAudit.lean", HERE / "Specifications.lean"]
    for path in files:
        problem = scan_text(read(path))
        require(not problem, f"{path}: prohibited declaration or proof placeholder {problem}")
    locks = json.loads(read(HERE / "statement_lock.json"))
    expected = {p for p in modules.values() if p.parent == SOURCES / "Statements"}
    require(len(locks) == 4 and {ROOT / d["file"] for d in locks.values()} == expected,
            "The statement file set has changed")
    audit = read(ROOT / "CoreAudit.lean").splitlines()
    for name, d in locks.items():
        text = read(ROOT / d["file"])
        require(hashlib.sha256(text.encode()).hexdigest() == d["sha256_lf"],
                f"Theorem interface changed: {name}")
        require(f"#print axioms {name}" in audit, f"Axiom query missing for {name}")
    print(f"Checked {len(modules)} modules and {len(locks)} theorem interfaces.", flush=True)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true", help="Run source and script checks only")
    parser.add_argument("--mathlib-cache", action="store_true", help="Retrieve the pinned Mathlib cache")
    parser.add_argument("--fresh", action="store_true",
                        help="Rehash build inputs and replay each project module in the Lean kernel")
    args = parser.parse_args()
    modules = preflight()
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S-%fZ")
    logs = HERE / "LocalLogs" / stamp
    logs.mkdir(parents=True)
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    print(f"Logs: {logs}", flush=True)

    def run(stage, *cmd):
        print(f"[{stage}] {' '.join(cmd)}", flush=True)
        log = logs / (stage + ".log")
        with log.open("wb") as stream:
            result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(read_log(log)[-4000:], file=sys.stderr)
            raise SystemExit(f"Failed at {stage}. See {log}")
        return read_log(log)

    run("tests", sys.executable, "Verification/test_audit.py")
    if args.preflight:
        print("Static checks passed. Lean has not run.")
        return

    version = read(ROOT / "lean-toolchain").strip().split(":v")[-1]
    require("version " + version + "," in run("toolchain", "lean", "--version"),
            "The Lean version does not match lean-toolchain.")
    manifest = ROOT / "lake-manifest.json"
    pinned = manifest.read_bytes()
    if args.mathlib_cache:
        run("cache", "lake", "exe", "cache", "get")
    run("build", "lake", *(["--rehash"] if args.fresh else []), "build")
    require(manifest.read_bytes() == pinned, "Lake changed the dependency manifest.")
    run("specifications", "lake", "env", "lean", "Verification/Specifications.lean")
    report = run("axioms", "lake", "env", "lean", "CoreAudit.lean")
    count = validate(read(ROOT / "CoreAudit.lean"), report)
    print(f"Axiom checks passed for {count} declarations.", flush=True)
    if args.fresh:
        roots = sorted({name.split(".")[0] for name in modules})
        result = run("kernel", "lake", "env", "leanchecker", "-v", *roots)
        checked = re.findall(r"^replaying (\S+)\s*$", result, re.M)
        require(sorted(checked) == sorted(modules), "Unexpected module set in kernel replay")
        print(f"Kernel replay passed for {len(checked)} modules.")
    print("Verification passed.")


if __name__ == "__main__":
    main()
