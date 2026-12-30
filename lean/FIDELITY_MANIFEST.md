# Statement-Fidelity and Lean 4.37.0 Audit Manifest: `quantum-pair-marginal-compatibility`

- **Author:** James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher
- **Manuscript:** *Volume-Free Quantum Pair-Marginal Compatibility on Bounded-Degree Graphs*
- **Toolchain:** `leanprover/lean4:v4.37.0` (Mathlib `v4.37.0`)
- **Commands Run (2026-12-30):** `sha256sum -c SHA256SUMS.txt`, `lake build --wfail`, `lake env leanchecker` on the project libraries, and `lake env lean Audit.lean` checking all 33 public theorems (0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`, 0 custom axioms).
- **Inventory:** 33 public theorem declarations audited in `Audit.lean` (17 in `QuantumWitnessesAndTransition.lean` and 16 in `PPTThresholdAndKernelBounds.lean`).
- **Axiom Footprint:** Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Not Formalized

No part of the main volume-free theorems, local lemma, or heap-inversion theory is formalized in Lean. Specifically, the following components are proved on paper only:

- Theorem 1.1 (both branches), including infinite-volume compactness.
- Theorem 1.2 (a) and (b).
- Theorem 2.3 (matching-heap inversion) and all of Sections 3, 4, and 5.
- Theorem 1.3(a): the coherent rank-one bound.
- Theorem 1.3(b): the Vizing, triple, and Haar constructions, and `r_mix(3, 2) = 1/5` as a statement about states.
- Theorem 1.3(c): the reduction from global states to Gram vectors, and the PPT statement for matrices (including complete positivity of `Phi_-` and the Werner `P_sym` family).

## Fidelity Breakdown Against This Paper

| Fidelity Category | Count |
|---|---:|
| `exact paper statement` | 4 |
| `finite-dim / quadratic-form core` | 4 |
| `algebraic sub-step` | 5 |
| `auxiliary, not in this paper` | 20 |
| **Total audited public theorems** | **33** |

## Verified SHA-256 Checksums (Core Lean and Build Files)

```text
4edce6bbae20eb2c7b10363a36b63e98b3b206204b1d8a4bdf8863f3ea8a5e7c  QuantumWitnessesAndTransition.lean
76752294e52d7836711839113b47d9a3d332d16491e57214c12d7403baad9be4  PPTThresholdAndKernelBounds.lean
c2614c8b69398116a85e2dc25e98a1bc3b1dec04ab8cb064f2297b040bd9bb3c  Audit.lean
a0f295f22c106b93d72d01ea5440619265cc4d1f3973c27c000290339179e8fa  lakefile.toml
e93777884324da3d91a1654d34bf098a4006effdfd5ae5d9c708fce559f3b188  lake-manifest.json
32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e  lean-toolchain
```

## Per-Theorem Fidelity and Axiom Inventory (All 33 Public Theorems)

### Module 1: `QuantumWitnessesAndTransition.lean` (17 theorems)

| # | Declaration | Fidelity | Axioms | Scope Note |
|---:|---|---|---|---|
| 1 | `capSlack_identity` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Cap slack identity for a three-qubit family not otherwise used in this paper. |
| 2 | `qubit_cap_and_positivity_bounds` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Scalar cap and positivity bounds for a three-qubit family not otherwise used in this paper. |
| 3 | `qubit_proj_cap_quadForm` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Complex `2 x 2` quadratic-form cap for a three-qubit family not otherwise used in this paper. |
| 4 | `qubit_block0_psd_and_cap_quadForm` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Complex `2 x 2` block positivity/cap for a three-qubit family not otherwise used in this paper. |
| 5 | `qubit_witness_block11_psd_quadForm` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Complex `2 x 2` witness block positivity for a three-qubit family not otherwise used in this paper. |
| 6 | `qubit_full_3qubit_witness_psd` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Full 8-dimensional three-qubit witness positivity for a family not otherwise used in this paper. |
| 7 | `qubit_witness_expectation_and_depol` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Witness score and depolarization bound for a three-qubit family not otherwise used in this paper. |
| 8 | `qubit_psd_floor_upper` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | PSD floor `z*(t) = -t^4/(2(1 - t - t^3))` upper bound, not used in this paper. |
| 9 | `qubit_psd_floor_attained` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Attainment of the PSD floor `z*(t)`, not used in this paper. |
| 10 | `qubit_psd_floor_exact_evals` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Exact rational evaluations of `z*(t)`, not used in this paper. |
| 11 | `centered_coord_norm_sq_le` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Zero-sum coordinate Cauchy-Schwarz inequality `d ||w_c||^2 <= (d - 1) sum_x ||w_x||^2` backing Sections 6.1 and 6.4. |
| 12 | `uniform_witness_block_psd` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Section 6.1 slice quadratic-form positivity of the uniform two-edge witness `W` for all `d >= 2`. |
| 13 | `uniform_witness_full_3qudit_psd` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Full three-qudit positivity `<psi, W psi> >= 0` on `C^{d x d x d}` for all `d >= 2` (Section 6.1). |
| 14 | `uniform_witness_excess_and_score` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Exact cap excess `1/(d - 1)` and negative witness score `-1/(d^2 - d + 1) < 0` for all `d >= 2` (Section 6.1). |
| 15 | `transition_necessity_from_gram` | `finite-dim / quadratic-form core` | `propext, Classical.choice, Quot.sound` | Normed-space Gram inequality behind necessity in Theorem 1.3(c) (Section 6.4); dephasing and Gram extraction from global states are paper-only. |
| 16 | `transition_sufficiency_psd_and_marginals` | `exact paper statement` | `propext, Classical.choice, Quot.sound` | Marginal equations, nonnegativity, and rank-one equality-block PSD behind sufficiency in Theorem 1.3(c) for all `d >= 3` (Section 6.4). |
| 17 | `transition_exact_ray_evals` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Exact rational critical ray excesses `s*(d)/(d - 1)` for `d = 3, 4, 5, 6, 8`: `28/59, 13/40, 84/341, 62/313, 57/401`. |

### Module 2: `PPTThresholdAndKernelBounds.lean` (16 theorems)

| # | Declaration | Fidelity | Axioms | Scope Note |
|---:|---|---|---|---|
| 1 | `ppt_threshold_iff` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Scalar real-number algebra `1 + eps - d*eps >= 0 <-> eps <= 1/(d - 1)` for `d >= 2`; matrix partial transpose and complete positivity in Theorem 1.3(c) are paper-only. |
| 2 | `npt_exact_min_eigenvalue_at_d_plus_one` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | `k = d + 1` deletion-ray NPT algebra; this paper instead uses the Werner `P_sym` family. |
| 3 | `npt_tuned_ray_exact_threshold` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Tuned `k = d + 1` deletion-ray threshold; this paper instead uses the Werner `P_sym` family. |
| 4 | `npt_exact_evals` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Exact rational evaluations for the `k = d + 1` deletion ray, not used in this paper. |
| 5 | `param_incident_overlap_le_half` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Parameter bound for `h = min(lambda/(4N), 1/(4096 M^3))` from an earlier version of this work. |
| 6 | `param_rounding_and_realization_bounds` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Rounding parameter bounds from an earlier version of this work. |
| 7 | `param_marginal_inversion_contraction` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Contraction parameter bound from an earlier version of this work. |
| 8 | `param_final_correction_lt_one` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Final correction parameter bound from an earlier version of this work. |
| 9 | `inclusion_exclusion_identities` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Combinatorial inclusion-exclusion identities from an earlier version of this work. |
| 10 | `spectral_gap_eigenvalue` | `finite-dim / quadratic-form core` | `propext, Classical.choice, Quot.sound` | Eigenvalue dichotomy `mu = 0 or mu >= 1/2` for PSD operators with `H^2 >= (1/2)H` (related to Remark 1.3). |
| 11 | `operator_spectral_gap_domination` | `finite-dim / quadratic-form core` | `propext, Classical.choice, Quot.sound` | Finite-dimensional self-adjoint operator bound `||(I - G)x||^2 <= 2 Re<x, Hx>` under `H^2 >= (1/2)H` (related to Remark 1.3). |
| 12 | `projection_sum_quadratic_gap` | `finite-dim / quadratic-form core` | `propext, Classical.choice, Quot.sound` | Finite-dimensional spectral-gap inequality `||(sum P_e)x||^2 >= (1 - D*alpha) Re<x, (sum P_e)x>` for sums of projections (related to Remark 1.3). |
| 13 | `projection_sum_kernel_domination` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Combines `projection_sum_quadratic_gap` with the auxiliary parameter `paramH` from an earlier version of this work. |
| 14 | `elementary_companion_positivity_iff` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Scalar matching positivity algebra `lambda^2/(K(1 - lambda^2))` backing the dimension-free Vizing specialization in Theorem 1.3(b). |
| 15 | `uniform_Z_upper_bound_iff` | `algebraic sub-step` | `propext, Classical.choice, Quot.sound` | Scalar diagonal `Z`-witness inequality backing `r(K_N, d, lambda) <= 1/((N - 1) p_d)` in Theorem 1.3(a). |
| 16 | `qubit_brauer_spin_concavity_and_threshold` | `auxiliary, not in this paper` | `propext, Classical.choice, Quot.sound` | Qubit Brauer-witness spin concavity giving `1/(K + 2)` from an earlier version of this work. |
