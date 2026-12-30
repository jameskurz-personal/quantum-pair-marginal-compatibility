# Lean 4.37.0 Companion Formalization: `quantum-pair-marginal-compatibility`

**Author:** James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher  
**Manuscript:** *Volume-Free Quantum Pair-Marginal Compatibility on Bounded-Degree Graphs*  
**Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`  
**License:** MIT

## Overview

This standalone Lean 4.37.0 library provides kernel-verified proofs of **33 public theorems** across two `module`-headed source files plus an audit file checking all 33 signatures and axiom footprints:

| File | Public Theorems | Mathematical Content |
|---|---:|---|
| [`QuantumWitnessesAndTransition.lean`](QuantumWitnessesAndTransition.lean) | 17 | Positivity and scores of the uniform two-edge witness `W` for all `d >= 2` (Section 6.1); the Gram-vector inequality behind necessity and the marginal equations and positivity behind sufficiency for the separable-ray transition (`d >= 3`, Theorem 1.3(c)); and witness and positivity-floor identities for a three-qubit family not otherwise used in this paper. |
| [`PPTThresholdAndKernelBounds.lean`](PPTThresholdAndKernelBounds.lean) | 16 | Scalar algebra of the threshold `1/(d - 1)` (Theorem 1.3(c)); finite-dimensional spectral-gap inequalities for sums of projections (related to Remark 1.3); scalar matching and diagonal-witness thresholds (Theorem 1.3(a)-(b)); and auxiliary deletion-ray, parameter, and spin inequalities from an earlier version of this work. |
| [`Audit.lean`](Audit.lean) | 33 audited | `#check` and `#print axioms` on all 33 public theorems. |

Every `.lean` file begins with the Lean 4 `module` header, compiles cleanly under `lake build --wfail` (0 errors, 0 warnings), passes independent kernel re-checking via `leanchecker`, contains 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`, and 0 custom axioms, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Scope and Paper-Only Parts

No part of Theorem 1.1, Theorem 1.2, or Theorem 2.3 is formalized in Lean. In Theorem 1.3, only the algebraic and quadratic-form steps listed above are formalized; the reductions from density matrices to these inequalities, the coherent rank-one, Vizing, triple, and Haar constructions, and the complete-positivity and Werner-state PPT arguments are proved on paper. See [`FIDELITY_MANIFEST.md`](FIDELITY_MANIFEST.md) and [`formalization.yaml`](formalization.yaml) for the full per-theorem status against this paper.

## Verification

Lean checks are run locally (GitHub Actions runs the Python verifier and LaTeX build only). From inside `lean/`:

```bash
./verify_all.sh
```

This runs four local checks:
1. SHA-256 checksum check against `SHA256SUMS.txt` and `formalization.yaml` syntax check.
2. `module`-header and forbidden-token scan across all `.lean` files.
3. Clean build under `lake build --wfail` (0 errors, 0 warnings).
4. Independent kernel verification via `leanchecker` and axiom audit of all 33 public theorems via `lake env lean Audit.lean`.
