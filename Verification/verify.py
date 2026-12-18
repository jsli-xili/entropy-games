#!/usr/bin/env python3
"""Build Lean and fail on unproved placeholders or unexpected axioms."""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "Verification" / "LocalLogs"
OUT.mkdir(parents=True, exist_ok=True)
files = [ROOT / "EntropyGames.lean", ROOT / "CoreAudit.lean", ROOT / "Verification" / "Specifications.lean"]
files += sorted((ROOT / "EntropyGames").rglob("*.lean"))
for path in files:
    source = path.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|sorryAx)\b|(?m:^\s*(axiom|constant)\s)", source):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
imports = set(re.findall(r"(?m)^import\s+(EntropyGames\.[A-Za-z0-9_.]+)\s*$", (ROOT / "EntropyGames.lean").read_text(encoding="utf-8")))
modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in (ROOT / "EntropyGames").rglob("*.lean")}
if imports != modules:
    sys.exit(f"Root import mismatch: missing={modules - imports}; extra={imports - modules}")

def run(args, name):
    process = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
    (OUT / name).write_text(process.stdout, encoding="utf-8")
    print(process.stdout, end="")
    if process.returncode:
        sys.exit(process.returncode)
    return process.stdout
run(["lake", "build"], "build.log")
run(["lake", "env", "lean", "Verification/Specifications.lean"], "specifications.log")
audit = run(["lake", "env", "lean", "CoreAudit.lean"], "axioms.log")
expected = ["upperResidual", "lowerResidual", "separatedLe", "positionalSaddle",
            "pathUpper", "pathLower", "lowerRowMargin", "diagonalRowIdentity",
            "greedy_exists", "greedyValueError", "greedyResidualRecovery", "gameSaddleRecovery", "tilted_nonneg", "matrixRowIdentity", "matrixUpperRows", "matrixLowerRows", "upperEdgeBound",
            "shortestPathNodup", "shortPath", "quiverPathPotential", "quiverReachablePotential", "reachable_refl", "reachable_step", "reachable_mono", "reachablePotential", "mem_reachSet", "reachSet_nonempty", "reachSet_closed", "reachSet_mono",
            "cutLog_nonneg", "discardedMass", "restrictedLowerRows", "stateRadius_ge_one", "statewiseSpectralUpper", "statewiseSpectralLower",
            "spectral_comparison", "optimal_positional_from_approx"]
declared = set()
for path in (ROOT / "EntropyGames").rglob("*.lean"):
    declared.update(re.findall(r"(?m)^theorem\s+([A-Za-z_][A-Za-z0-9_]*)\b", path.read_text(encoding="utf-8")))
if declared != set(expected):
    sys.exit(f"Theorem audit coverage mismatch: missing={declared - set(expected)}; extra={set(expected) - declared}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem in expected:
    pattern = r"'EntropyGames\." + theorem + r"' depends on axioms:\s*\[([^\]]*)\]"
    match = re.search(pattern, audit)
    if match is None:
        if re.search(r"'EntropyGames\." + theorem + r"' does not depend on any axioms", audit):
            continue
        sys.exit(f"Missing audit result for {theorem}")
    actual = {part.strip() for part in match.group(1).split(",") if part.strip()}
    if not actual <= allowed:
        sys.exit(f"Unexpected axioms for {theorem}: {actual - allowed}")
print(f"All {len(expected)} listed theorems built and passed the axiom audit.")
