"""Check the output of Lean's #print axioms commands against an allowlist."""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read_log(path):
    data = Path(path).read_bytes()
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        return data.decode("utf-16")
    return data.decode("utf-8-sig", errors="strict")


def validate(source, log):
    names = re.findall(r"^\s*#print axioms (\S+)\s*$", source, re.M)
    expected = set(names)
    if not expected or len(names) != len(expected):
        raise ValueError("Missing or duplicate commands in the audit source")
    log = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", log)
    found = {}
    pattern = (
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]"
        r"|does not depend on any axioms)"
    )
    for m in re.finditer(pattern, log):
        name = m[1]
        if name in found:
            raise ValueError(f"Duplicate axiom report: {name}")
        found[name] = {x.strip() for x in (m[2] or "").split(",") if x.strip()}
    missing = expected - found.keys()
    extra = found.keys() - expected
    bad = {name: sorted(axioms - ALLOWED) for name, axioms in found.items() if axioms - ALLOWED}
    if missing or extra or bad:
        raise ValueError(f"Audit failed; missing={sorted(missing)}, extra={sorted(extra)}, disallowed={bad}")
    return len(expected)


if __name__ == "__main__":
    try:
        source = Path(sys.argv[1]).read_text(encoding="utf-8-sig")
        count = validate(source, read_log(sys.argv[2]))
    except (OSError, UnicodeError, ValueError, IndexError) as e:
        raise SystemExit(str(e)) from e
    print(f"Axiom audit passed for {count} declarations")
