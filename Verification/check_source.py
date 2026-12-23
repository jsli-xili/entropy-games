"""Scan Lean sources for prohibited declarations, placeholders, and trust-bypass tokens."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|implemented_by|extern)\b"
    r"|(?m:^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|constant|unsafe)\b)"
)
BYPASS_RE = re.compile(
    r"\b(?:debug\.skipKernelTC|Lean\.trustCompiler|addDeclUnchecked)\b"
    r"|(?m:^\s*partial\s+def\b)"
)


def strip_comments_and_strings(s: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                depth += 1
                i += 2
            elif s.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if s[i] == "\n" else " ")
                i += 1
        elif s.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = len(s) if j < 0 else j
        elif s[i] == '"':
            out.append(" ")
            i += 1
            while i < len(s):
                if s[i] == "\\":
                    i += 2
                elif s[i] == '"':
                    i += 1
                    break
                else:
                    if s[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(s[i])
            i += 1
    if depth:
        raise ValueError("unclosed block comment")
    return "".join(out)


def scan_text(text: str) -> str | None:
    code = strip_comments_and_strings(text)
    bad = FORBIDDEN_RE.search(code) or BYPASS_RE.search(code)
    return bad.group().strip() if bad else None


def main() -> None:
    sources = (
        sorted(ROOT.glob("*.lean"))
        + sorted((ROOT / "Lean").rglob("*.lean"))
        + sorted((ROOT / "Verification").glob("*.lean"))
    )
    for path in sources:
        hit = scan_text(path.read_text(encoding="utf-8-sig"))
        if hit:
            raise SystemExit(f"Trust-bypass token in {path.relative_to(ROOT)}: {hit}")
    print(f"Static trust-bypass scan: {len(sources)} source files passed")


if __name__ == "__main__":
    main()
