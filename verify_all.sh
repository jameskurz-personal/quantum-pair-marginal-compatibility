#!/usr/bin/env bash
# verify_all.sh: one-command deterministic verification of the Python 3
# verification suite, YAML citation metadata, social preview dimensions,
# and temporary-directory LaTeX compilation of paper/paper.tex.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --with-lean | --help]

Runs the verification pipeline:
  1. Zero-dependency Python 3 verifier (scripts/verify_quantum_marginals.py)
     executed under `python3 -B -W error`.
  2. YAML validation of CITATION.cff and lean/formalization.yaml
     (if ruby or PyYAML is installed).
  3. Social-preview PNG header check (assets/social-preview.png is 1280x640).
  4. Temporary-directory LaTeX compilation of paper/paper.tex with zero-warning
     verification (if tectonic or pdflatex is installed, skipped when
     `--python-only` is passed).
  5. Optional Lean 4.37.0 companion verification (`lean/verify_all.sh`) when
     `--with-lean` is passed.

Options:
  --python-only   Run Python verifier, YAML checks, and asset check; skip LaTeX and Lean.
  --with-lean     Also run the local Lean 4.37.0 companion verifier (`lean/verify_all.sh`).
  --help, -h      Show this help message.
EOF
}

RUN_LATEX=1
RUN_LEAN=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only)
      RUN_LATEX=0
      RUN_LEAN=0
      ;;
    --with-lean)
      RUN_LEAN=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
  shift
done

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [[ -n "${PYTHON:-}" ]]; then
  PY="$PYTHON"
else
  PY=""
  for cand in /opt/homebrew/bin/python3.12 python3.12 python3.11 python3.10 python3; do
    if command -v "$cand" >/dev/null 2>&1; then
      PY="$cand"
      break
    fi
  done
fi

command -v "$PY" >/dev/null 2>&1 || { echo "Python 3 not found." >&2; exit 1; }

unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
START_TS=$SECONDS
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
SKIPPED=0

echo "=== Deterministic Python verifier ($PY)"
if "$PY" -B -W error "$DIR/scripts/verify_quantum_marginals.py" >"$OUT/verify.out" 2>"$OUT/verify.err"; then
  cat "$OUT/verify.out"
  echo "  PASS: scripts/verify_quantum_marginals.py"
else
  echo "  FAIL: scripts/verify_quantum_marginals.py" >&2
  cat "$OUT/verify.out" "$OUT/verify.err" >&2
  exit 1
fi

echo "=== Metadata and asset checks"
if command -v ruby >/dev/null 2>&1; then
  ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/CITATION.cff"
  echo "  PASS: CITATION.cff parsed (ruby YAML)"
  if [[ -f "$DIR/lean/formalization.yaml" ]]; then
    ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed (ruby YAML)"
  fi
elif "$PY" -B -c 'import yaml' 2>/dev/null; then
  "$PY" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/CITATION.cff"
  echo "  PASS: CITATION.cff parsed (PyYAML)"
  if [[ -f "$DIR/lean/formalization.yaml" ]]; then
    "$PY" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed (PyYAML)"
  fi
else
  echo "  SKIP: neither ruby nor PyYAML found for YAML validation"
  SKIPPED=1
fi

"$PY" -B - "$DIR/assets/social-preview.png" <<'PY'
import struct, sys
from pathlib import Path
p = Path(sys.argv[1])
data = p.read_bytes()
assert data[:8] == b"\x89PNG\r\n\x1a\n", "invalid PNG signature"
w, h = struct.unpack(">II", data[16:24])
assert (w, h) == (1280, 640), f"expected 1280x640, got {w}x{h}"
print(f"  PASS: {p.name} verified ({w}x{h} PNG)")
PY

if [[ "$RUN_LATEX" -eq 1 ]]; then
  echo "=== Temporary-directory LaTeX build"
  mkdir -p "$OUT/tex"
  cp "$DIR/paper/paper.tex" "$OUT/tex/paper.tex"
  if command -v tectonic >/dev/null 2>&1; then
    (
      cd "$OUT/tex"
      tectonic -X compile paper.tex --keep-logs >"$OUT/tex.out" 2>"$OUT/tex.err"
      test -s paper.pdf
      if grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >/dev/null 2>&1; then
        echo "  FAIL: paper/paper.tex produced LaTeX warnings or bad boxes" >&2
        grep -iE "warning|overfull|underfull|undefined|error" paper.log | grep -v "infwarerr" >&2
        exit 1
      fi
    )
    echo "  PASS: paper/paper.tex temp-dir build (tectonic, 0 warnings)"
  elif command -v pdflatex >/dev/null 2>&1; then
    (
      cd "$OUT/tex"
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null
      test -s paper.pdf
      if grep -iE "warning|overfull|underfull|undefined" paper.log | grep -v "infwarerr" >/dev/null 2>&1; then
        echo "  FAIL: paper/paper.tex produced LaTeX warnings or bad boxes" >&2
        grep -iE "warning|overfull|underfull|undefined" paper.log | grep -v "infwarerr" >&2
        exit 1
      fi
    )
    echo "  PASS: paper/paper.tex temp-dir build (pdflatex, 3 passes, 0 warnings)"
  else
    echo "  SKIP: neither tectonic nor pdflatex found; skipped temp-dir LaTeX build"
    SKIPPED=1
  fi
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  echo "=== Lean 4.37.0 companion verification"
  bash "$DIR/lean/verify_all.sh"
fi

ELAPSED=$((SECONDS - START_TS))
echo
echo "Result"
if [[ "$SKIPPED" -eq 0 ]]; then
  echo "  PASS (${ELAPSED}s)"
  echo "Verification checks passed."
else
  echo "  PARTIAL (core checks passed; optional tool skipped, ${ELAPSED}s)"
fi
