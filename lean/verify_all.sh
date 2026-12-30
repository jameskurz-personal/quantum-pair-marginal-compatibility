#!/usr/bin/env bash
# Portable verification suite for the Lean 4.37.0 companion library of
#   "Volume-Free Quantum Pair-Marginal Compatibility on Bounded-Degree Graphs"
# Prerequisites: Lean 4.37.0 (lake on PATH or $HOME/.elan/bin/lake), python3, sha256sum/shasum.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

LEAN_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LAKE="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
if [ ! -x "$LAKE" ]; then
  echo "ERROR: 'lake' executable not found on PATH or at \$HOME/.elan/bin/lake." >&2
  exit 1
fi

cd "$LEAN_DIR"

echo "========================================================================"
echo "Quantum Pair-Marginal Compatibility: Lean 4.37.0 Verification Suite"
echo "========================================================================"

echo "=== [1/4] SHA-256 Integrity & YAML Parse Check ==="
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
elif command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS.txt
else
  echo "ERROR: Neither sha256sum nor shasum found." >&2
  exit 1
fi

if command -v ruby >/dev/null 2>&1; then
  ruby -ryaml -e 'YAML.safe_load_file(ARGV[0])' formalization.yaml
  echo "YAML check PASSED: formalization.yaml parses cleanly."
fi

echo ""
echo "=== [2/4] Module-Header & Forbidden-Token Hygiene Audit ==="
python3 -W error - <<'PYEOF'
import re

lean_files = [
    "QuantumWitnessesAndTransition.lean",
    "PPTThresholdAndKernelBounds.lean",
    "Audit.lean",
]
for path in lean_files:
    with open(path, encoding="utf-8") as f:
        first_line = f.readline().strip()
        rest = f.read()
    if first_line != "module":
        raise SystemExit(f"ERROR: {path} does not start with 'module' (got {first_line!r})")
    src = first_line + "\n" + rest
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    for tok in [
        r"\bsorry\b",
        r"\badmit\b",
        r"\bnative_decide\b",
        r"\bunsafe\b",
        r"^\s*(?:private\s+)?axiom\b",
    ]:
        if re.search(tok, src, re.MULTILINE):
            raise SystemExit(f"ERROR: Forbidden token {tok} found in code of {path}!")

print(f"Hygiene audit PASSED: {len(lean_files)}/3 files start with 'module'; "
      "0 sorry/admit/native_decide/unsafe/custom axioms.")
PYEOF

echo ""
echo "=== [3/4] Lean 4.37.0 Build (--wfail) ==="
"$LAKE" build --wfail

echo ""
echo "=== [4/4] Independent Kernel Check (leanchecker) & 33/33 Axiom Audit ==="
"$LAKE" env leanchecker -v QuantumWitnessesAndTransition PPTThresholdAndKernelBounds Audit
AUDIT_OUT="$("$LAKE" env lean Audit.lean 2>&1)"
python3 -W error - "$AUDIT_OUT" <<'PYEOF'
import re, sys

out = sys.argv[1]
if "warning:" in out or "error:" in out or "sorryAx" in out:
    raise SystemExit(f"ERROR: Lean audit emitted warning/error/sorry:\n{out}")

allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
    decl = m.group(1)
    axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
    if not axs.issubset(allowed):
        raise SystemExit(f"ERROR: Disallowed axioms for {decl}: {sorted(axs)}")
    found[decl] = axs
for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
    found[m.group(1)] = set()

if len(found) != 33:
    raise SystemExit(f"ERROR: Expected 33 audited public theorems, got {len(found)}")

print(f"Axiom audit PASSED: {len(found)}/33 public theorems depend strictly on {sorted(allowed)}.")
PYEOF

echo ""
echo "Lean 4.37.0 verification checks passed."
