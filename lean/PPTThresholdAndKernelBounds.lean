module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

/-!
# PPT Threshold Algebra, Spectral-Gap Inequalities, Scalar Matching Bounds, and Auxiliary Lemmas

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified companion formalization covering:

1. **Scalar PPT Threshold Algebra `ε_NPT(d) = 1 / (d - 1)` (Theorem 1.3(c), Section 6.4) and Auxiliary Deletion-Ray Algebra:**
   - Exact real-number equivalence `1 + ε - d ε ≥ 0 ↔ ε ≤ 1 / (d - 1)` for all `d ≥ 2`, plus
     lower-bound nonnegativity (`ppt_threshold_iff`). Matrix partial transpose and complete
     positivity are proved on paper.
   - Auxiliary `k = d + 1` deletion-ray NPT algebra (`npt_exact_min_eigenvalue_at_d_plus_one`,
     `npt_tuned_ray_exact_threshold`, `npt_exact_evals`); not used in this paper, which proves
     exactness for all `d ≥ 2` via the Werner `P_sym` family.

2. **Auxiliary Contraction Parameters and Inclusion-Exclusion Identities (from an earlier version of this work):**
   - Parameter inequalities for `M = C(N, 2)`, `δ = 1 / (16 M)`, `h = min(λ / (4 N), 1 / (4096 M³))`
     (`param_incident_overlap_le_half`, `param_rounding_and_realization_bounds`,
     `param_marginal_inversion_contraction`, `param_final_correction_lt_one`) and scalar
     inclusion-exclusion identities (`inclusion_exclusion_identities`).

3. **Finite-Dimensional Spectral-Gap and Projection-Sum Inequalities (related to Remark 1.3):**
   - For any self-adjoint PSD linear operator `H` on a finite-dimensional real or complex
     inner-product space (`RCLike 𝕜`) satisfying `H² ≥ (1/2) H`:
     every eigenvalue satisfies `μ = 0 ∨ μ ≥ 1/2` (`spectral_gap_eigenvalue`), and
     `2 Re⟨x, H x⟩ ≥ ‖(I - G) x‖²` where `G` is the orthogonal projection onto `ker H`
     (`operator_spectral_gap_domination`).
   - For any finite family of orthogonal projections `{P_e}` where disjoint pairs commute and
     each `e` has at most `D` incident neighbors with overlap `≤ α`:
     `‖(∑_e P_e) x‖² ≥ (1 - D α) Re⟨x, (∑_e P_e) x⟩` (`projection_sum_quadratic_gap`),
     plus an auxiliary specialization (`projection_sum_kernel_domination`) using `paramH`.

4. **Scalar Matching and Diagonal-Witness Thresholds (Theorem 1.3(a)-(b)) and Auxiliary Spin Concavity:**
   - Scalar weighted matching positivity threshold `1 + K(ε - ε / λ²) ≥ 0 ↔ ε ≤ λ² / (K (1 - λ²))`
     and specialization `1 / (K (d² - 1))` at `λ = 1 / d` (`elementary_companion_positivity_iff`).
   - Scalar uniform `Z`-witness upper bound `ε ≤ d / (2 ⌊d/2⌋ (N - 1))` (`uniform_Z_upper_bound_iff`).
   - Auxiliary qubit Brauer-witness spin-concavity inequality giving `ε ≤ 1 / (K + 2)`
     (`qubit_brauer_spin_concavity_and_threshold`, from an earlier version of this work).

**Scope boundary:** No part of Theorem 1.1, Theorem 1.2, or Theorem 2.3 is formalized here.
This module formalizes only the scalar threshold algebra, finite-dimensional spectral-gap
inequalities for sums of projections, and auxiliary parameter and spin inequalities listed above.
All matrix partial-transpose, complete-positivity, matching-sum, cluster-expansion, and
infinite-volume compactness arguments remain proved on paper.
-/

@[expose] public section

namespace QuantumPairMarginals.PPTAndKernel

open Finset
open scoped BigOperators InnerProductSpace

/-! ## Section 1: Exact PPT Threshold `ε_NPT(d) = 1 / (d - 1)` -/

/-- Exact PPT threshold equivalence for all `d ≥ 2` and `ε ∈ ℝ`:
`1 + ε - d ε ≥ 0 ↔ ε ≤ 1 / (d - 1)`. Consequently, any partial-transpose eigenvalue `μ`
obeying the Choi lower bound `(1 + ε) - μ ≤ d ε` is nonnegative whenever `ε ≤ 1 / (d - 1)`. -/
theorem ppt_threshold_iff (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) :
    (0 ≤ 1 + ε - (d : ℝ) * ε ↔ ε ≤ 1 / ((d : ℝ) - 1)) ∧
    (∀ μ : ℝ, (1 + ε) - μ ≤ (d : ℝ) * ε → ε ≤ 1 / ((d : ℝ) - 1) → 0 ≤ μ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : 0 < (d : ℝ) - 1 := by linarith
  have hiff : 0 ≤ 1 + ε - (d : ℝ) * ε ↔ ε ≤ 1 / ((d : ℝ) - 1) := by
    rw [le_div_iff₀ hdm1]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_⟩
  intro μ hchoi hε
  have hnn := hiff.mpr hε
  linarith

/-- Deletion rank `k = d + 1` complementary-state NPT witness for all `d ≥ 2`:
excess `ε_d = (d + 1) / (d² - d - 1) > 1 / (d - 1)` and exact partial-transpose expectation
on the maximally entangled state `|φ⟩` equals `-1 / (d (d² - d - 1)) < 0`. -/
theorem npt_exact_min_eigenvalue_at_d_plus_one (d : ℕ) (hd : 2 ≤ d) :
    let dr : ℝ := d
    let denom : ℝ := dr ^ 2 - dr - 1
    1 / (dr - 1) < (dr + 1) / denom ∧
    (1 - (dr + 1) / dr) / denom = -(1 / (dr * denom)) ∧
    -(1 / (dr * denom)) < 0 := by
  intro dr denom
  have hd2 : (2 : ℝ) ≤ dr := by dsimp [dr]; exact_mod_cast hd
  have hdr_pos : 0 < dr := by linarith
  have hdm1_pos : 0 < dr - 1 := by linarith
  have hden_pos : 0 < denom := by dsimp [denom]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hdm1_pos hden_pos]
    dsimp [denom]
    nlinarith
  · field_simp [hdr_pos.ne', hden_pos.ne']
    ring
  · have : 0 < 1 / (dr * denom) := by positivity
    linarith

/-- Exact saturation of the PPT threshold `ε_NPT(d) = 1 / (d - 1)` along the tuned `k = d + 1`
deletion ray `Y(s) = (1 - s) I + s (d² / (d² - d - 1)) (I - Π)` for all `d ≥ 2` and `s ∈ ℝ`:
with excess `ε(s) = s (d + 1) / (d² - d - 1)`, the maximally entangled expectation of `Y(s)^Γ`
equals `1 - (d - 1) ε(s) = 1 + ε(s) - d ε(s)`, which is strictly negative iff `ε(s) > 1 / (d - 1)`. -/
theorem npt_tuned_ray_exact_threshold (d : ℕ) (hd : 2 ≤ d) (s : ℝ) :
    let dr : ℝ := d
    let denom : ℝ := dr ^ 2 - dr - 1
    let ε : ℝ := s * ((dr + 1) / denom)
    let lam : ℝ := (1 - s) + s * (dr ^ 2 / denom) * (1 - (dr + 1) / dr)
    lam = 1 + ε - dr * ε ∧
    (lam < 0 ↔ 1 / (dr - 1) < ε) := by
  intro dr denom ε lam
  have hd2 : (2 : ℝ) ≤ dr := by dsimp [dr]; exact_mod_cast hd
  have hdr_pos : 0 < dr := by linarith
  have hdm1_pos : 0 < dr - 1 := by linarith
  have hden_pos : 0 < denom := by dsimp [denom]; nlinarith
  have hden_ne : dr ^ 2 - dr - 1 ≠ 0 := hden_pos.ne'
  have hlam : lam = 1 + ε - dr * ε := by
    have hmul : lam * denom = (1 + ε - dr * ε) * denom := by
      dsimp [lam, ε, denom]
      have h1 : (dr ^ 2 / (dr ^ 2 - dr - 1)) * (1 - (dr + 1) / dr) = -(dr / (dr ^ 2 - dr - 1)) := by
        have h1' : 1 - (dr + 1) / dr = -(1 / dr) := by
          field_simp [hdr_pos.ne']
          ring
        rw [h1']
        field_simp [hdr_pos.ne']
      rw [mul_assoc s (dr ^ 2 / (dr ^ 2 - dr - 1)), h1]
      have h2 : s * (-(dr / (dr ^ 2 - dr - 1))) * (dr ^ 2 - dr - 1) = -(s * dr) := by
        rw [mul_assoc, neg_mul, div_mul_cancel₀ _ hden_ne]
        ring
      have h3 : s * ((dr + 1) / (dr ^ 2 - dr - 1)) * (dr ^ 2 - dr - 1) = s * (dr + 1) := by
        rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
      calc
        (1 - s + s * -(dr / (dr ^ 2 - dr - 1))) * (dr ^ 2 - dr - 1)
          = (1 - s) * (dr ^ 2 - dr - 1) + s * -(dr / (dr ^ 2 - dr - 1)) * (dr ^ 2 - dr - 1) := by ring
        _ = (1 - s) * (dr ^ 2 - dr - 1) + -(s * dr) := by rw [h2]
        _ = (dr ^ 2 - dr - 1) + (1 - dr) * (s * (dr + 1)) := by ring
        _ = (dr ^ 2 - dr - 1) + (1 - dr) * (s * ((dr + 1) / (dr ^ 2 - dr - 1)) * (dr ^ 2 - dr - 1)) := by rw [h3]
        _ = (1 + s * ((dr + 1) / (dr ^ 2 - dr - 1)) - dr * (s * ((dr + 1) / (dr ^ 2 - dr - 1)))) *
              (dr ^ 2 - dr - 1) := by ring
    exact mul_right_cancel₀ hden_pos.ne' hmul
  refine ⟨hlam, ?_⟩
  rw [hlam, div_lt_iff₀ hdm1_pos]
  constructor <;> intro h <;> linarith

/-- Exact rational evaluations of the `k = d + 1` NPT minimum eigenvalue `-1 / (d(d² - d - 1))`
for `d = 4, 8, 16, 32` (including `-1 / 31712` at `d = 32`). -/
theorem npt_exact_evals :
    -(1 / ((4 : ℝ) * (4 ^ 2 - 4 - 1))) = -(1 / 44 : ℝ) ∧
    -(1 / ((8 : ℝ) * (8 ^ 2 - 8 - 1))) = -(1 / 440 : ℝ) ∧
    -(1 / ((16 : ℝ) * (16 ^ 2 - 16 - 1))) = -(1 / 3824 : ℝ) ∧
    -(1 / ((32 : ℝ) * (32 ^ 2 - 32 - 1))) = -(1 / 31712 : ℝ) := by
  norm_num

/-! ## Section 2: Auxiliary Contraction Parameters & Inclusion-Exclusion -/

/-- Edge count `M(N) = C(N, 2)` as a real number. -/
noncomputable def edgeCountR (N : ℕ) : ℝ :=
  ((Nat.choose N 2 : ℕ) : ℝ)

/-- Rounding threshold `δ(N) = 1 / (16 M)`. -/
noncomputable def paramDelta (N : ℕ) : ℝ :=
  1 / (16 * edgeCountR N)

/-- Low-eigenvalue slice bound `h(N, λ) = min(λ / (4 N), 1 / (4096 M³))`. -/
noncomputable def paramH (N : ℕ) (lam : ℝ) : ℝ :=
  min (lam / (4 * (N : ℝ))) (1 / (4096 * edgeCountR N ^ 3))

private lemma edgeCountR_ge_three (N : ℕ) (hN : 3 ≤ N) : (3 : ℝ) ≤ edgeCountR N := by
  unfold edgeCountR
  have h1 : Nat.choose 3 2 ≤ Nat.choose N 2 := Nat.choose_le_choose 2 hN
  have h2 : Nat.choose 3 2 = 3 := by decide
  rw [h2] at h1
  exact_mod_cast h1

private lemma paramH_pos (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 0 < lam) :
    0 < paramH N lam := by
  unfold paramH
  have hM : (3 : ℝ) ≤ edgeCountR N := edgeCountR_ge_three N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact lt_min (by positivity) (by positivity)

/-- Auxiliary incident-overlap contraction parameter (from an earlier version):
for `N ≥ 3` and `λ > 0`, `2 (N - 2) h / λ ≤ 1 / 2` (in fact `< 1 / 2`). -/
theorem param_incident_overlap_le_half (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 0 < lam) :
    2 * ((N : ℝ) - 2) * paramH N lam / lam ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hh : paramH N lam ≤ lam / (4 * (N : ℝ)) := min_le_left _ _
  have hstep : 2 * ((N : ℝ) - 2) * paramH N lam / lam ≤
      2 * ((N : ℝ) - 2) * (lam / (4 * (N : ℝ))) / lam := by
    gcongr
  have hsimp : 2 * ((N : ℝ) - 2) * (lam / (4 * (N : ℝ))) / lam = ((N : ℝ) - 2) / (2 * (N : ℝ)) := by
    field_simp [hlam.ne', hNpos.ne']
    ring
  rw [hsimp] at hstep
  have hlt : ((N : ℝ) - 2) / (2 * (N : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Auxiliary rounding-inversion and realization norm bounds (from an earlier version):
for `N ≥ 3` and `λ > 0`, `6 √h < 1 / 2` and `δ + 6 h < 1`. -/
theorem param_rounding_and_realization_bounds (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 0 < lam) :
    6 * Real.sqrt (paramH N lam) < 1 / 2 ∧
    paramDelta N + 6 * paramH N lam < 1 := by
  have hM : (3 : ℝ) ≤ edgeCountR N := edgeCountR_ge_three N hN
  have hM2 : (9 : ℝ) ≤ edgeCountR N ^ 2 := by nlinarith
  have hM3 : (27 : ℝ) ≤ edgeCountR N ^ 3 := by nlinarith
  have hh_pos : 0 < paramH N lam := paramH_pos N hN lam hlam
  have hh_le : paramH N lam ≤ 1 / (4096 * edgeCountR N ^ 3) := min_le_right _ _
  have hh_num : paramH N lam ≤ 1 / (4096 * 27 : ℝ) := by
    refine le_trans hh_le ?_
    gcongr
  have hsqrt : 6 * Real.sqrt (paramH N lam) < 1 / 2 := by
    have h1 : Real.sqrt (paramH N lam) < 1 / 12 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  have hdel : paramDelta N ≤ 1 / 48 := by
    unfold paramDelta
    have : (48 : ℝ) ≤ 16 * edgeCountR N := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  exact ⟨hsqrt, by linarith⟩

/-- Auxiliary marginal-inversion contraction bound (from an earlier version):
for `N ≥ 3` and `λ > 0`, `8 M √(2 M h) ≤ 8 / √2048 < 18 / 100` (and `< 1 / 2`). -/
theorem param_marginal_inversion_contraction (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 0 < lam) :
    0 < 8 * edgeCountR N * Real.sqrt (2 * edgeCountR N * paramH N lam) ∧
    8 * edgeCountR N * Real.sqrt (2 * edgeCountR N * paramH N lam) ≤ 8 / Real.sqrt 2048 ∧
    8 / Real.sqrt 2048 < 18 / 100 ∧
    8 * edgeCountR N * Real.sqrt (2 * edgeCountR N * paramH N lam) < 1 / 2 := by
  have hM : (3 : ℝ) ≤ edgeCountR N := edgeCountR_ge_three N hN
  have hMpos : 0 < edgeCountR N := by linarith
  have hh_pos : 0 < paramH N lam := paramH_pos N hN lam hlam
  have hpos_lhs : 0 < 8 * edgeCountR N * Real.sqrt (2 * edgeCountR N * paramH N lam) := by
    positivity
  have hh_le : paramH N lam ≤ 1 / (4096 * edgeCountR N ^ 3) := min_le_right _ _
  have h2Mh : 2 * edgeCountR N * paramH N lam ≤ 1 / (2048 * edgeCountR N ^ 2) := by
    calc
      2 * edgeCountR N * paramH N lam
        ≤ 2 * edgeCountR N * (1 / (4096 * edgeCountR N ^ 3)) := by gcongr
      _ = 1 / (2048 * edgeCountR N ^ 2) := by
            field_simp [hMpos.ne']
            ring
  have hsqrt_le : Real.sqrt (2 * edgeCountR N * paramH N lam) ≤
      1 / (edgeCountR N * Real.sqrt 2048) := by
    have hrhs : Real.sqrt (1 / (2048 * edgeCountR N ^ 2)) =
        1 / (edgeCountR N * Real.sqrt 2048) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hMpos.le, mul_comm]
    rw [← hrhs]
    exact Real.sqrt_le_sqrt h2Mh
  have hbound1 : 8 * edgeCountR N * Real.sqrt (2 * edgeCountR N * paramH N lam) ≤
      8 / Real.sqrt 2048 := by
    calc
      8 * edgeCountR N * Real.sqrt (2 * edgeCountR N * paramH N lam)
        ≤ 8 * edgeCountR N * (1 / (edgeCountR N * Real.sqrt 2048)) := by gcongr
      _ = 8 / Real.sqrt 2048 := by
            field_simp [hMpos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2048)).ne']
  have hbound2 : 8 / Real.sqrt 2048 < 18 / 100 := by
    have hsqrt2048_pos : 0 < Real.sqrt 2048 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hsqrt2048_pos (by norm_num)]
    have hsq : (800 / 18 : ℝ) ^ 2 < 2048 := by norm_num
    have hlt : (800 / 18 : ℝ) < Real.sqrt 2048 := by
      rw [Real.lt_sqrt (by norm_num)]
      exact hsq
    linarith
  exact ⟨hpos_lhs, hbound1, hbound2, by linarith⟩

/-- Auxiliary final positivity correction bound (from an earlier version):
for `N ≥ 3` and `λ > 0`, `8 M (δ + 6 h + 2 M h) < 1`. -/
theorem param_final_correction_lt_one (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 0 < lam) :
    8 * edgeCountR N * (paramDelta N + 6 * paramH N lam + 2 * edgeCountR N * paramH N lam) < 1 := by
  have hM : (3 : ℝ) ≤ edgeCountR N := edgeCountR_ge_three N hN
  have hMpos : 0 < edgeCountR N := by linarith
  have _hh_pos : 0 < paramH N lam := paramH_pos N hN lam hlam
  have hh_le : paramH N lam ≤ 1 / (4096 * edgeCountR N ^ 3) := min_le_right _ _
  have hterm1 : 8 * edgeCountR N * paramDelta N = 1 / 2 := by
    unfold paramDelta
    field_simp [hMpos.ne']
    ring
  have hterm2 : 48 * edgeCountR N * paramH N lam ≤ 1 / 768 := by
    calc
      48 * edgeCountR N * paramH N lam
        ≤ 48 * edgeCountR N * (1 / (4096 * edgeCountR N ^ 3)) := by gcongr
      _ = 48 / (4096 * edgeCountR N ^ 2) := by
            field_simp [hMpos.ne']
      _ ≤ 48 / (4096 * 9) := by
            have : (9 : ℝ) ≤ edgeCountR N ^ 2 := by nlinarith
            gcongr
      _ = 1 / 768 := by norm_num
  have hterm3 : 16 * edgeCountR N ^ 2 * paramH N lam ≤ 1 / 768 := by
    calc
      16 * edgeCountR N ^ 2 * paramH N lam
        ≤ 16 * edgeCountR N ^ 2 * (1 / (4096 * edgeCountR N ^ 3)) := by gcongr
      _ = 16 / (4096 * edgeCountR N) := by
            field_simp [hMpos.ne']
      _ ≤ 16 / (4096 * 3) := by gcongr
      _ = 1 / 768 := by norm_num
  have hexp :
      8 * edgeCountR N * (paramDelta N + 6 * paramH N lam + 2 * edgeCountR N * paramH N lam) =
      8 * edgeCountR N * paramDelta N + 48 * edgeCountR N * paramH N lam +
      16 * edgeCountR N ^ 2 * paramH N lam := by ring
  linarith

/-- Auxiliary inclusion-exclusion combinatorial identities (from an earlier version):
1. `C(N - 2, 2) - (N - 2)² + C(N - 1, 2) = 0` for all `N ≥ 2`.
2. `C(N, 2) + N (N - 2) + C(N - 1, 2) ≤ 4 C(N, 2)` for all `N ≥ 3`. -/
theorem inclusion_exclusion_identities (N : ℕ) (hN : 2 ≤ N) :
    ((Nat.choose (N - 2) 2 : ℕ) : ℝ) - (((N - 2 : ℕ) : ℝ)) ^ 2 +
      ((Nat.choose (N - 1) 2 : ℕ) : ℝ) = 0 ∧
    (3 ≤ N →
      ((Nat.choose N 2 : ℕ) : ℝ) + (N : ℝ) * ((N - 2 : ℕ) : ℝ) +
        ((Nat.choose (N - 1) 2 : ℕ) : ℝ) ≤ 4 * ((Nat.choose N 2 : ℕ) : ℝ)) := by
  have hchoose2 : ∀ k : ℕ, ((Nat.choose k 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    intro k
    have hnat : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hcast : (2 : ℝ) * ((Nat.choose k 2 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel] at hcast
      push_cast at hcast ⊢
      linarith
  have h1 : ((Nat.choose (N - 2) 2 : ℕ) : ℝ) - (((N - 2 : ℕ) : ℝ)) ^ 2 +
      ((Nat.choose (N - 1) 2 : ℕ) : ℝ) = 0 := by
    rw [hchoose2 (N - 2), hchoose2 (N - 1)]
    have hN1 : 1 ≤ N := by omega
    rw [Nat.cast_sub hN, Nat.cast_sub hN1]
    push_cast
    ring
  refine ⟨h1, ?_⟩
  intro hN3
  rw [hchoose2 N, hchoose2 (N - 1)]
  have hN1 : 1 ≤ N := by omega
  rw [Nat.cast_sub hN, Nat.cast_sub hN1]
  push_cast
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  nlinarith

/-! ## Section 3: Operator-Algebraic Spectral-Gap & Projection-Sum Kernel Domination -/

/-- Eigenvalue spectral-gap lemma: on any real or complex inner-product space
(`RCLike 𝕜`), if a linear operator `H` is positive semidefinite (`0 ≤ Re⟨v, H v⟩`) and obeys
`H² ≥ (1/2) H` (expressed as `(1/2) Re⟨v, H v⟩ ≤ ‖H v‖²`), then every real eigenvalue `μ` of
`H` satisfies `μ = 0 ∨ 1/2 ≤ μ`. -/
theorem spectral_gap_eigenvalue {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (H : E →ₗ[𝕜] E)
    (hH_psd : ∀ v : E, 0 ≤ RCLike.re ⟪v, H v⟫_𝕜)
    (hH_gap : ∀ v : E, (1 / 2 : ℝ) * RCLike.re ⟪v, H v⟫_𝕜 ≤ ‖H v‖ ^ 2)
    (μ : ℝ) (v : E) (hv : v ≠ 0) (heig : H v = (μ : 𝕜) • v) :
    μ = 0 ∨ (1 / 2 : ℝ) ≤ μ := by
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hre : RCLike.re ⟪v, H v⟫_𝕜 = μ * ‖v‖ ^ 2 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hnorm : ‖H v‖ ^ 2 = μ ^ 2 * ‖v‖ ^ 2 := by
    rw [heig, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hμ_nn : 0 ≤ μ := by
    have h1 := hH_psd v
    rw [hre] at h1
    exact nonneg_of_mul_nonneg_left h1 hv_pos
  have hquad : (1 / 2 : ℝ) * μ ≤ μ ^ 2 := by
    have h2 := hH_gap v
    rw [hre, hnorm] at h2
    nlinarith
  by_cases h0 : μ = 0
  · exact Or.inl h0
  · right
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm h0)
    nlinarith

/-- Full finite-dimensional operator-algebraic spectral-gap domination `2 H ≥ I - G`:
on any finite-dimensional real or complex inner-product space `E`, let `H : E →ₗ[𝕜] E` be
self-adjoint (`H.IsSymmetric`), positive semidefinite (`0 ≤ Re⟨v, H v⟩`), and satisfy
`H² ≥ (1/2) H` (`(1/2) Re⟨v, H v⟩ ≤ ‖H v‖²`). Let `G` be the orthogonal projection onto `ker H`.
Then for every vector `x : E`,
`‖x - G x‖² = Re⟨x, x - G x⟩ ≤ 2 Re⟨x, H x⟩`. -/
theorem operator_spectral_gap_domination {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (H : E →ₗ[𝕜] E) (hH_sym : H.IsSymmetric)
    (hH_psd : ∀ v : E, 0 ≤ RCLike.re ⟪v, H v⟫_𝕜)
    (hH_gap : ∀ v : E, (1 / 2 : ℝ) * RCLike.re ⟪v, H v⟫_𝕜 ≤ ‖H v‖ ^ 2)
    (x : E) :
    let G := (LinearMap.ker H).starProjection
    ‖x - G x‖ ^ 2 = RCLike.re ⟪x, x - G x⟫_𝕜 ∧
    ‖x - G x‖ ^ 2 ≤ 2 * RCLike.re ⟪x, H x⟫_𝕜 := by
  intro G
  -- First show ‖x - G x‖² = Re⟨x, x - G x⟩ by orthogonality of G x ∈ ker H and x - G x ∈ (ker H)ᗮ
  have hGx_mem : G x ∈ LinearMap.ker H := (LinearMap.ker H).starProjection_apply_mem x
  have hperp : x - G x ∈ (LinearMap.ker H)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have horth : ⟪G x, x - G x⟫_𝕜 = 0 := hperp (G x) hGx_mem
  have hnorm_eq_re : ‖x - G x‖ ^ 2 = RCLike.re ⟪x, x - G x⟫_𝕜 := by
    have hsplit : x = G x + (x - G x) := by abel
    calc
      ‖x - G x‖ ^ 2 = RCLike.re ⟪x - G x, x - G x⟫_𝕜 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      _ = RCLike.re (⟪G x, x - G x⟫_𝕜 + ⟪x - G x, x - G x⟫_𝕜) := by
        rw [horth, zero_add]
      _ = RCLike.re ⟪G x + (x - G x), x - G x⟫_𝕜 := by rw [inner_add_left]
      _ = RCLike.re ⟪x, x - G x⟫_𝕜 := by rw [← hsplit]
  -- Diagonalize H in an orthonormal eigenbasis
  let n := Module.finrank 𝕜 E
  let b := hH_sym.eigenvectorBasis (rfl : Module.finrank 𝕜 E = n)
  let μ := hH_sym.eigenvalues (rfl : Module.finrank 𝕜 E = n)
  -- Express Re⟨x, H x⟩ = ∑ i, μ i * ‖b.repr x i‖²
  have hre_Hx : RCLike.re ⟪x, H x⟫_𝕜 = ∑ i : Fin n, μ i * ‖b.repr x i‖ ^ 2 := by
    have hinner : ⟪x, H x⟫_𝕜 = ∑ i : Fin n, ⟪b.repr x i, b.repr (H x) i⟫_𝕜 := by
      rw [← b.repr.inner_map_map x (H x), PiLp.inner_apply]
    rw [hinner, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [b, μ]
    rw [hH_sym.eigenvectorBasis_apply_self_apply rfl x i, RCLike.inner_apply,
      mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  -- Express ‖x - G x‖² = ∑ i, ‖b.repr (x - G x) i‖²
  have hnorm_y : ‖x - G x‖ ^ 2 = ∑ i : Fin n, ‖b.repr (x - G x) i‖ ^ 2 := by
    rw [← b.repr.norm_map (x - G x), EuclideanSpace.norm_sq_eq]
  -- Compare term-by-term on the eigenbasis
  have hterm : ∀ i : Fin n, ‖b.repr (x - G x) i‖ ^ 2 ≤ 2 * (μ i * ‖b.repr x i‖ ^ 2) := by
    intro i
    have hbi_ne : b i ≠ 0 := b.orthonormal.ne_zero i
    have hbi_eig : H (b i) = (μ i : 𝕜) • b i := hH_sym.apply_eigenvectorBasis rfl i
    rcases spectral_gap_eigenvalue H hH_psd hH_gap (μ i) (b i) hbi_ne hbi_eig with hμ0 | hμhalf
    · -- μ i = 0 implies b i ∈ ker H, so ⟨b i, x - G x⟩ = 0
      have hbi_ker : b i ∈ LinearMap.ker H := by
        rw [LinearMap.mem_ker, hbi_eig, hμ0, RCLike.ofReal_zero, zero_smul]
      have hrepr0 : b.repr (x - G x) i = 0 := by
        rw [b.repr_apply_apply]
        exact hperp (b i) hbi_ker
      rw [hrepr0, hμ0]
      norm_num
    · -- μ i ≥ 1/2 > 0 implies ⟨b i, G x⟩ = 0, so b.repr (x - G x) i = b.repr x i
      have hμ_ne : (μ i : 𝕜) ≠ 0 := by
        have : μ i ≠ 0 := by linarith
        exact_mod_cast this
      have hG_zero : ⟪b i, G x⟫_𝕜 = 0 := by
        have h1 : (μ i : 𝕜) * ⟪b i, G x⟫_𝕜 = 0 := by
          calc
            (μ i : 𝕜) * ⟪b i, G x⟫_𝕜
              = starRingEnd 𝕜 (μ i : 𝕜) * ⟪b i, G x⟫_𝕜 := by
                  rw [RCLike.conj_ofReal]
            _ = ⟪(μ i : 𝕜) • b i, G x⟫_𝕜 := by rw [inner_smul_left]
            _ = ⟪H (b i), G x⟫_𝕜 := by rw [hbi_eig]
            _ = ⟪b i, H (G x)⟫_𝕜 := hH_sym (b i) (G x)
            _ = ⟪b i, 0⟫_𝕜 := by rw [LinearMap.mem_ker.mp hGx_mem]
            _ = 0 := inner_zero_right _
        exact (mul_eq_zero.mp h1).resolve_left hμ_ne
      have hrepr_eq : b.repr (x - G x) i = b.repr x i := by
        rw [b.repr_apply_apply, b.repr_apply_apply, inner_sub_right, hG_zero, sub_zero]
      rw [hrepr_eq]
      have hsq_nn : 0 ≤ ‖b.repr x i‖ ^ 2 := sq_nonneg _
      nlinarith
  have hineq : ‖x - G x‖ ^ 2 ≤ 2 * RCLike.re ⟪x, H x⟫_𝕜 := by
    rw [hnorm_y, hre_Hx, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  exact ⟨hnorm_eq_re, hineq⟩

/-- Projection-sum quadratic gap inequality:
given any finite family of orthogonal projections `{P_e}_{e ∈ ι}` (`P_e` self-adjoint and
idempotent) and a symmetric adjacency relation `inc e f` such that:
- non-incident (disjoint) projections commute (`P_e ∘ P_f = P_f ∘ P_e`),
- incident projections satisfy `|Re⟨P_e x, P_f x⟩| ≤ α ‖P_e x‖ ‖P_f x‖` (`α ≥ 0`),
- every `e` has at most `D` incident neighbors (`∀ e, (univ.filter (inc e)).card ≤ D`),
letting `H = ∑ e, P_e`, we have for every `x : E`:
`‖H x‖² ≥ (1 - D α) Re⟨x, H x⟩` and `0 ≤ Re⟨x, H x⟩`. -/
theorem projection_sum_quadratic_gap {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι]
    (P : ι → E →ₗ[𝕜] E)
    (hP_sym : ∀ e, (P e).IsSymmetric)
    (hP_idem : ∀ e, P e ∘ₗ P e = P e)
    (inc : ι → ι → Prop) [DecidableRel inc]
    (hinc_sym : ∀ e f, inc e f → inc f e)
    (hinc_irrefl : ∀ e, ¬inc e e)
    (hcomm : ∀ e f, e ≠ f → ¬inc e f → P e ∘ₗ P f = P f ∘ₗ P e)
    (α : ℝ) (hα : 0 ≤ α)
    (hoverlap : ∀ e f, inc e f → ∀ x : E,
      |RCLike.re ⟪P e x, P f x⟫_𝕜| ≤ α * ‖P e x‖ * ‖P f x‖)
    (D : ℕ) (hdeg : ∀ e : ι, (Finset.univ.filter (fun f => inc e f)).card ≤ D)
    (x : E) :
    let H : E →ₗ[𝕜] E := ∑ e : ι, P e
    0 ≤ RCLike.re ⟪x, H x⟫_𝕜 ∧
    (1 - (D : ℝ) * α) * RCLike.re ⟪x, H x⟫_𝕜 ≤ ‖H x‖ ^ 2 := by
  intro H
  have hPe_re : ∀ e : ι, RCLike.re ⟪x, P e x⟫_𝕜 = ‖P e x‖ ^ 2 := by
    intro e
    have h1 : ⟪x, P e x⟫_𝕜 = ⟪P e x, P e x⟫_𝕜 := by
      calc
        ⟪x, P e x⟫_𝕜 = ⟪x, P e (P e x)⟫_𝕜 := by
            have := LinearMap.congr_fun (hP_idem e) x
            simpa [LinearMap.comp_apply] using congrArg (fun y => ⟪x, y⟫_𝕜) this.symm
        _ = ⟪P e x, P e x⟫_𝕜 := (hP_sym e x (P e x)).symm
    rw [h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hH_re : RCLike.re ⟪x, H x⟫_𝕜 = ∑ e : ι, ‖P e x‖ ^ 2 := by
    have hHx : H x = ∑ e : ι, P e x := by simp [H]
    rw [hHx, inner_sum, map_sum]
    exact Finset.sum_congr rfl (fun e _ => hPe_re e)
  have hH_psd : 0 ≤ RCLike.re ⟪x, H x⟫_𝕜 := by
    rw [hH_re]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Expand ‖H x‖² = ∑_e ∑_f Re⟨P_e x, P_f x⟩
  have hHnorm_sq : ‖H x‖ ^ 2 = ∑ e : ι, ∑ f : ι, RCLike.re ⟪P e x, P f x⟫_𝕜 := by
    have hHx : H x = ∑ e : ι, P e x := by simp [H]
    calc
      ‖H x‖ ^ 2 = RCLike.re ⟪H x, H x⟫_𝕜 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      _ = ∑ e : ι, ∑ f : ι, RCLike.re ⟪P e x, P f x⟫_𝕜 := by
        rw [hHx, sum_inner, map_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [inner_sum, map_sum]
  -- Lower bound each pair (e, f)
  have hpair_lb : ∀ e f : ι,
      RCLike.re ⟪P e x, P f x⟫_𝕜 ≥
        if e = f then ‖P e x‖ ^ 2
        else if inc e f then -(α / 2) * (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2)
        else 0 := by
    intro e f
    split_ifs with hef hinc
    · subst hef
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    · have hov := hoverlap e f hinc x
      have habs : -(α * ‖P e x‖ * ‖P f x‖) ≤ RCLike.re ⟪P e x, P f x⟫_𝕜 :=
        neg_le_of_abs_le hov
      have hamgm : 2 * (‖P e x‖ * ‖P f x‖) ≤ ‖P e x‖ ^ 2 + ‖P f x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖P e x‖ - ‖P f x‖)]
      nlinarith
    · -- Commuting orthogonal projections have Re⟨P_e x, P_f x⟩ = ‖P_e (P_f x)‖² ≥ 0
      have hc := hcomm e f hef hinc
      have heq : ⟪P e x, P f x⟫_𝕜 = ⟪P e (P f x), P e (P f x)⟫_𝕜 := by
        have hPf2 : P f (P f x) = P f x := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hP_idem f) x
        have hPe2 : P e (P e (P f x)) = P e (P f x) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hP_idem e) (P f x)
        have hcomm_x : P e (P f x) = P f (P e x) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hc x
        calc
          ⟪P e x, P f x⟫_𝕜 = ⟪P e x, P f (P f x)⟫_𝕜 := by rw [hPf2]
          _ = ⟪P f (P e x), P f x⟫_𝕜 := (hP_sym f (P e x) (P f x)).symm
          _ = ⟪P e (P f x), P f x⟫_𝕜 := by rw [hcomm_x]
          _ = ⟪P e (P e (P f x)), P f x⟫_𝕜 := by rw [hPe2]
          _ = ⟪P e (P f x), P e (P f x)⟫_𝕜 := hP_sym e (P e (P f x)) (P f x)
      rw [heq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      exact sq_nonneg _
  -- Sum the pairwise lower bounds
  have hsum_ge :
      (∑ e : ι, ‖P e x‖ ^ 2) -
        (α / 2) * ∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f),
          (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2) ≤ ‖H x‖ ^ 2 := by
    rw [hHnorm_sq]
    have hsplit : ∀ e : ι,
        ‖P e x‖ ^ 2 - (α / 2) * ∑ f ∈ Finset.univ.filter (fun f => inc e f),
            (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2) ≤
          ∑ f : ι, RCLike.re ⟪P e x, P f x⟫_𝕜 := by
      intro e
      have h1 :
          ∑ f : ι, (if e = f then ‖P e x‖ ^ 2
            else if inc e f then -(α / 2) * (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2)
            else 0) ≤
          ∑ f : ι, RCLike.re ⟪P e x, P f x⟫_𝕜 :=
        Finset.sum_le_sum (fun f _ => hpair_lb e f)
      have h2 :
          ∑ f : ι, (if e = f then ‖P e x‖ ^ 2
            else if inc e f then -(α / 2) * (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2)
            else 0) =
          ‖P e x‖ ^ 2 - (α / 2) * ∑ f ∈ Finset.univ.filter (fun f => inc e f),
            (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
        simp only [↓reduceIte]
        have herase :
            ∑ f ∈ Finset.univ.erase e,
              (if e = f then ‖P e x‖ ^ 2
                else if inc e f then -(α / 2) * (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2)
                else 0) =
            ∑ f ∈ Finset.univ.filter (fun f => inc e f),
              (-(α / 2) * (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2)) := by
          have hsub : Finset.univ.filter (fun f => inc e f) ⊆ Finset.univ.erase e := by
            intro f hf
            rw [Finset.mem_filter] at hf
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ f⟩
            rintro rfl
            exact hinc_irrefl f hf.2
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl (fun f hf => ?_)
            have hinc_ef : inc e f := (Finset.mem_filter.mp hf).2
            have hef : e ≠ f := fun h => hinc_irrefl f (h ▸ hinc_ef)
            simp [hef, hinc_ef]
          · intro f hf hnot
            have hef : e ≠ f := (Finset.mem_erase.mp hf).1.symm
            have hni : ¬inc e f := by
              intro hi
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩)
            simp [hef, hni]
        rw [herase, ← Finset.mul_sum]
        ring
      linarith
    have hsum_all := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hsplit e)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
    exact hsum_all
  -- Bound the incident double sum by 2 D ∑_e ‖P_e x‖² using symmetry of `inc`
  have hdouble :
      ∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2) ≤
        2 * (D : ℝ) * ∑ e : ι, ‖P e x‖ ^ 2 := by
    have hpart1 :
        ∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), ‖P e x‖ ^ 2 ≤
          (D : ℝ) * ∑ e : ι, ‖P e x‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hd_le : ((Finset.univ.filter (fun f => inc e f)).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast hdeg e
      exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
    have hpart2 :
        ∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), ‖P f x‖ ^ 2 =
          ∑ f : ι, ∑ e ∈ Finset.univ.filter (fun e => inc f e), ‖P f x‖ ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun e _ => ?_))
      by_cases h : inc e f
      · simp [h, hinc_sym e f h]
      · have h2 : ¬inc f e := fun hfe => h (hinc_sym f e hfe)
        simp [h, h2]
    have hpart2_le :
        ∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), ‖P f x‖ ^ 2 ≤
          (D : ℝ) * ∑ f : ι, ‖P f x‖ ^ 2 := by
      rw [hpart2]
      exact hpart1
    have hadd :
        ∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), (‖P e x‖ ^ 2 + ‖P f x‖ ^ 2) =
        (∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), ‖P e x‖ ^ 2) +
        (∑ e : ι, ∑ f ∈ Finset.univ.filter (fun f => inc e f), ‖P f x‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
    linarith
  have hfinal : (1 - (D : ℝ) * α) * ∑ e : ι, ‖P e x‖ ^ 2 ≤ ‖H x‖ ^ 2 := by
    nlinarith
  rw [hH_re]
  exact ⟨by rw [← hH_re]; exact hH_psd, hfinal⟩

/-- Auxiliary joint-kernel domination using `paramH`:
on any finite-dimensional real or complex inner-product space, if orthogonal projections
`{P_e}` have incident degree `≤ 2 (N - 2)` (`N ≥ 3`) and pairwise incident overlap
`≤ h(N, λ) / λ` (`λ > 0`), with disjoint pairs commuting, then `H = ∑_e P_e` obeys
`H² ≥ (1/2) H` and therefore `2 Re⟨x, H x⟩ ≥ ‖(I - G) x‖²` for every vector `x`, where
`G` is the orthogonal projection onto `ker H`. -/
theorem projection_sum_kernel_domination {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι]
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 0 < lam)
    (P : ι → E →ₗ[𝕜] E)
    (hP_sym : ∀ e, (P e).IsSymmetric)
    (hP_idem : ∀ e, P e ∘ₗ P e = P e)
    (inc : ι → ι → Prop) [DecidableRel inc]
    (hinc_sym : ∀ e f, inc e f → inc f e)
    (hinc_irrefl : ∀ e, ¬inc e e)
    (hcomm : ∀ e f, e ≠ f → ¬inc e f → P e ∘ₗ P f = P f ∘ₗ P e)
    (hoverlap : ∀ e f, inc e f → ∀ x : E,
      |RCLike.re ⟪P e x, P f x⟫_𝕜| ≤ (paramH N lam / lam) * ‖P e x‖ * ‖P f x‖)
    (hdeg : ∀ e : ι, (Finset.univ.filter (fun f => inc e f)).card ≤ 2 * (N - 2))
    (x : E) :
    let H : E →ₗ[𝕜] E := ∑ e : ι, P e
    let G := (LinearMap.ker H).starProjection
    ‖x - G x‖ ^ 2 ≤ 2 * RCLike.re ⟪x, H x⟫_𝕜 := by
  intro H G
  have hα_nn : 0 ≤ paramH N lam / lam :=
    div_nonneg (paramH_pos N hN lam hlam).le hlam.le
  have hH_sym : H.IsSymmetric := by
    intro u v
    have hu : H u = ∑ e : ι, P e u := by simp [H]
    have hv : H v = ∑ e : ι, P e v := by simp [H]
    rw [hu, hv, sum_inner, inner_sum]
    exact Finset.sum_congr rfl (fun e _ => hP_sym e u v)
  have hH_psd : ∀ v : E, 0 ≤ RCLike.re ⟪v, H v⟫_𝕜 := fun v =>
    (projection_sum_quadratic_gap P hP_sym hP_idem inc hinc_sym hinc_irrefl hcomm
      (paramH N lam / lam) hα_nn hoverlap (2 * (N - 2)) hdeg v).1
  have hDα : ((2 * (N - 2) : ℕ) : ℝ) * (paramH N lam / lam) ≤ 1 / 2 := by
    have h2N : 2 ≤ N := by omega
    have hcast : ((2 * (N - 2) : ℕ) : ℝ) = 2 * ((N : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub h2N]
      push_cast
      ring
    rw [hcast, mul_div_assoc']
    exact param_incident_overlap_le_half N hN lam hlam
  have hH_gap : ∀ v : E, (1 / 2 : ℝ) * RCLike.re ⟪v, H v⟫_𝕜 ≤ ‖H v‖ ^ 2 := by
    intro v
    have hq := (projection_sum_quadratic_gap P hP_sym hP_idem inc hinc_sym hinc_irrefl hcomm
      (paramH N lam / lam) hα_nn hoverlap (2 * (N - 2)) hdeg v).2
    have hpsd := hH_psd v
    have hcoef : (1 / 2 : ℝ) ≤ 1 - ((2 * (N - 2) : ℕ) : ℝ) * (paramH N lam / lam) := by linarith
    have hmul : (1 / 2 : ℝ) * RCLike.re ⟪v, H v⟫_𝕜 ≤
        (1 - ((2 * (N - 2) : ℕ) : ℝ) * (paramH N lam / lam)) * RCLike.re ⟪v, H v⟫_𝕜 :=
      mul_le_mul_of_nonneg_right hcoef hpsd
    linarith
  exact (operator_spectral_gap_domination H hH_sym hH_psd hH_gap x).2

/-! ## Section 4: Elementary Companion & Qubit Brauer-Witness Spin Concavity -/

/-- Scalar weighted matching positivity bound (Theorem 1.3(b), Section 6.2):
for `0 < λ < 1`, `K ≥ 1`, and `ε ∈ ℝ`, the weighted matching factor lower bound satisfies
`1 + K (ε - ε / λ²) ≥ 0 ↔ ε ≤ λ² / (K (1 - λ²))`.
At `λ = 1 / d` (`d ≥ 2`), this specializes identically to `1 / (K (d² - 1))`. -/
theorem elementary_companion_positivity_iff (lam ε : ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (0 ≤ 1 + (K : ℝ) * (ε - ε / lam ^ 2) ↔ ε ≤ lam ^ 2 / ((K : ℝ) * (1 - lam ^ 2))) ∧
    (∀ d : ℕ, 2 ≤ d →
      ((1 / (d : ℝ)) ^ 2) / ((K : ℝ) * (1 - (1 / (d : ℝ)) ^ 2)) =
        1 / ((K : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlam2_pos : 0 < lam ^ 2 := by positivity
  have h1ml2_pos : 0 < 1 - lam ^ 2 := by nlinarith
  have hiff : 0 ≤ 1 + (K : ℝ) * (ε - ε / lam ^ 2) ↔
      ε ≤ lam ^ 2 / ((K : ℝ) * (1 - lam ^ 2)) := by
    have hrew : 1 + (K : ℝ) * (ε - ε / lam ^ 2) =
        (lam ^ 2 - (K : ℝ) * (1 - lam ^ 2) * ε) / lam ^ 2 := by
      field_simp [hlam2_pos.ne']
      ring
    rw [hrew, div_nonneg_iff, le_div_iff₀ (mul_pos hKpos h1ml2_pos)]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · linarith
      · linarith
    · intro h
      left
      exact ⟨by linarith, hlam2_pos.le⟩
  refine ⟨hiff, ?_⟩
  intro d hd
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd2m1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  field_simp [hdpos.ne', hKpos.ne', hd2m1.ne']

/-- Scalar `N`-dependent upper bound from the balanced diagonal `Z`-witness (Theorem 1.3(a), Section 6.1):
for `N ≥ 2`, `d ≥ 2`, with `p = 2 ⌊d/2⌋ / d > 0`,
`N p - N (N - 1) ε p² ≥ 0 ↔ ε ≤ d / (2 ⌊d/2⌋ (N - 1))`. -/
theorem uniform_Z_upper_bound_iff (N d : ℕ) (hN : 2 ≤ N) (hd : 2 ≤ d) (ε : ℝ) :
    let p : ℝ := (2 * ((d / 2 : ℕ) : ℝ)) / (d : ℝ)
    0 ≤ (N : ℝ) * p - (N : ℝ) * ((N : ℝ) - 1) * ε * p ^ 2 ↔
      ε ≤ (d : ℝ) / (2 * ((d / 2 : ℕ) : ℝ) * ((N : ℝ) - 1)) := by
  intro p
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2_pos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d / 2)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hrew : (N : ℝ) * p - (N : ℝ) * ((N : ℝ) - 1) * ε * p ^ 2 =
      ((N : ℝ) * p) * (1 - ((N : ℝ) - 1) * p * ε) := by ring
  rw [hrew, mul_nonneg_iff_of_pos_left (mul_pos hNpos hp_pos)]
  have hdenom_pos : 0 < 2 * ((d / 2 : ℕ) : ℝ) * ((N : ℝ) - 1) := by positivity
  rw [le_div_iff₀ hdenom_pos]
  have hp_eq : ((N : ℝ) - 1) * p * ε =
      (2 * ((d / 2 : ℕ) : ℝ) * ((N : ℝ) - 1) * ε) / (d : ℝ) := by
    dsimp [p]
    ring
  rw [hp_eq]
  constructor
  · intro h
    have h1 : (2 * ((d / 2 : ℕ) : ℝ) * ((N : ℝ) - 1) * ε) / (d : ℝ) ≤ 1 := by linarith
    have h2 := (div_le_one hdpos).mp h1
    linarith
  · intro h
    have h1 : (2 * ((d / 2 : ℕ) : ℝ) * ((N : ℝ) - 1) * ε) / (d : ℝ) ≤ 1 :=
      (div_le_one hdpos).mpr (by linarith)
    linarith

/-- Odd-ceiling matching index `K(N) = 2 ⌈N/2⌉ - 1` (equals `N - 1` for even `N` and `N` for odd `N`). -/
def brauerK (N : ℕ) : ℕ :=
  2 * ((N + 1) / 2) - 1

/-- Auxiliary qubit Brauer-witness spin-concavity inequality and `1 / (K + 2)` threshold:
for every `N ≥ 2`, with `K = 2 ⌈N/2⌉ - 1` and `κ = 2 / (K + 1)`, the spin-sector polynomial
`f(S) = S(S + 1) - (1 + κ) S²` is concave on `[S_min, N / 2]` (where `S_min = 0` for even `N`
and `S_min = 1/2` for odd `N`), attaining its minimum `f_min` at both endpoints:
1. For even `N`: `f(S) = (2 / N) S (N/2 - S) ≥ 0` on `[0, N/2]`, giving witness floor `O_min = -(N - 1)`
   and Bell-deletion feasibility `-(N(N-1)/2) ε (2 + κ) ≥ O_min ↔ ε ≤ 1 / (K + 2)`.
2. For odd `N`: `f(S) - N / (2(N + 1)) = (2 / (N + 1)) (S - 1/2) (N/2 - S) ≥ 0` on `[1/2, N/2]`,
   giving witness floor `O_min = -N(N - 1)/(N + 1)` and Bell-deletion feasibility
   `-(N(N-1)/2) ε (2 + κ) ≥ O_min ↔ ε ≤ 1 / (K + 2)`.
3. Exact evaluations: `1 / (K + 2)` equals `1/5` at `N = 3`, `1/5` at `N = 4`, and `1/7` at `N = 5`. -/
theorem qubit_brauer_spin_concavity_and_threshold (N : ℕ) (hN : 2 ≤ N) :
    let Nr : ℝ := N
    let Kr : ℝ := (brauerK N : ℝ)
    let κ : ℝ := 2 / (Kr + 1)
    let Smin : ℝ := if Even N then 0 else 1 / 2
    let fmin : ℝ := if Even N then 0 else Nr / (2 * (Nr + 1))
    let Omin : ℝ := 2 * fmin - Nr * (2 - κ) / 2
    -- (1) Exact spin-concavity lower bound on [Smin, N/2]
    (∀ S : ℝ, Smin ≤ S → S ≤ Nr / 2 →
      fmin ≤ S * (S + 1) - (1 + κ) * S ^ 2) ∧
    -- (2) Exact feasibility equivalence to ε ≤ 1 / (K + 2)
    (∀ ε : ℝ, Omin ≤ -(Nr * (Nr - 1) / 2) * ε * (2 + κ) ↔ ε ≤ 1 / (Kr + 2)) ∧
    -- (3) Exact values for N = 3, 4, 5
    (1 / ((brauerK 3 : ℝ) + 2) = 1 / 5 ∧
      1 / ((brauerK 4 : ℝ) + 2) = 1 / 5 ∧
      1 / ((brauerK 5 : ℝ) + 2) = 1 / 7) := by
  intro Nr Kr κ Smin fmin Omin
  have hN2 : (2 : ℝ) ≤ Nr := by dsimp [Nr]; exact_mod_cast hN
  have hNpos : 0 < Nr := by linarith
  have hNm1 : 0 < Nr - 1 := by linarith
  have hevals :
      1 / ((brauerK 3 : ℝ) + 2) = 1 / 5 ∧
      1 / ((brauerK 4 : ℝ) + 2) = 1 / 5 ∧
      1 / ((brauerK 5 : ℝ) + 2) = 1 / 7 := by
    unfold brauerK
    norm_num
  rcases Nat.even_or_odd N with heven | hodd
  · -- Even N: N = 2m, K = N - 1, κ = 2 / N
    obtain ⟨m, rfl⟩ := heven
    have hm1 : 1 ≤ m := by omega
    have hK_eq : brauerK (m + m) = m + m - 1 := by
      unfold brauerK
      omega
    have hKr : Kr = Nr - 1 := by
      dsimp [Kr, Nr]
      rw [hK_eq, Nat.cast_sub (by omega : 1 ≤ m + m), Nat.cast_one]
    have hκ : κ = 2 / Nr := by
      dsimp [κ]
      rw [hKr]
      ring_nf
    have hSmin : Smin = 0 := by simp [Smin, Even, show ∃ k, m + m = k + k from ⟨m, rfl⟩]
    have hfmin : fmin = 0 := by simp [fmin, Even, show ∃ k, m + m = k + k from ⟨m, rfl⟩]
    have hconc : ∀ S : ℝ, Smin ≤ S → S ≤ Nr / 2 → fmin ≤ S * (S + 1) - (1 + κ) * S ^ 2 := by
      intro S hS0 hS1
      rw [hSmin] at hS0
      rw [hfmin, hκ]
      have hid : S * (S + 1) - (1 + 2 / Nr) * S ^ 2 = (2 / Nr) * S * (Nr / 2 - S) := by
        field_simp [hNpos.ne']
        ring
      rw [hid]
      have : 0 ≤ Nr / 2 - S := by linarith
      positivity
    have hthresh : ∀ ε : ℝ, Omin ≤ -(Nr * (Nr - 1) / 2) * ε * (2 + κ) ↔ ε ≤ 1 / (Kr + 2) := by
      intro ε
      have hOmin : Omin = -(Nr - 1) := by
        dsimp [Omin]
        rw [hfmin, hκ]
        field_simp [hNpos.ne']
        ring
      have hrhs : -(Nr * (Nr - 1) / 2) * ε * (2 + κ) = -((Nr - 1) * (Nr + 1) * ε) := by
        rw [hκ]
        field_simp [hNpos.ne']
      have hKp2 : Kr + 2 = Nr + 1 := by rw [hKr]; ring
      rw [hOmin, hrhs, hKp2, le_div_iff₀ (by linarith : 0 < Nr + 1)]
      constructor <;> intro h <;> nlinarith
    exact ⟨hconc, hthresh, hevals⟩
  · -- Odd N: N = 2m + 1, K = N, κ = 2 / (N + 1)
    have hnot_even : ¬Even N := Nat.not_even_iff_odd.mpr hodd
    obtain ⟨m, rfl⟩ := hodd
    have hK_eq : brauerK (2 * m + 1) = 2 * m + 1 := by
      unfold brauerK
      omega
    have hKr : Kr = Nr := by
      dsimp [Kr, Nr]
      rw [hK_eq]
    have hκ : κ = 2 / (Nr + 1) := by
      dsimp [κ]
      rw [hKr]
    have hSmin : Smin = 1 / 2 := by simp [Smin, hnot_even]
    have hfmin : fmin = Nr / (2 * (Nr + 1)) := by simp [fmin, hnot_even]
    have hNp1 : 0 < Nr + 1 := by linarith
    have hNp2 : 0 < Nr + 2 := by linarith
    have hconc : ∀ S : ℝ, Smin ≤ S → S ≤ Nr / 2 → fmin ≤ S * (S + 1) - (1 + κ) * S ^ 2 := by
      intro S hS0 hS1
      rw [hSmin] at hS0
      rw [hfmin, hκ]
      have hid : S * (S + 1) - (1 + 2 / (Nr + 1)) * S ^ 2 - Nr / (2 * (Nr + 1)) =
          (2 / (Nr + 1)) * (S - 1 / 2) * (Nr / 2 - S) := by
        field_simp [hNp1.ne']
        ring
      have h1 : 0 ≤ S - 1 / 2 := by linarith
      have h2 : 0 ≤ Nr / 2 - S := by linarith
      have hnn : 0 ≤ (2 / (Nr + 1)) * (S - 1 / 2) * (Nr / 2 - S) := by positivity
      linarith
    have hthresh : ∀ ε : ℝ, Omin ≤ -(Nr * (Nr - 1) / 2) * ε * (2 + κ) ↔ ε ≤ 1 / (Kr + 2) := by
      intro ε
      have hOmin : Omin = -(Nr * (Nr - 1) / (Nr + 1)) := by
        dsimp [Omin]
        rw [hfmin, hκ]
        field_simp [hNp1.ne']
        ring
      have hrhs : -(Nr * (Nr - 1) / 2) * ε * (2 + κ) =
          -(Nr * (Nr - 1) * (Nr + 2) * ε / (Nr + 1)) := by
        rw [hκ]
        field_simp [hNp1.ne']
        ring
      rw [hOmin, hrhs, hKr, le_div_iff₀ hNp2]
      have hfac : 0 < Nr * (Nr - 1) / (Nr + 1) := by positivity
      constructor
      · intro h
        have h1 : (Nr * (Nr - 1) / (Nr + 1)) * ((Nr + 2) * ε) ≤ Nr * (Nr - 1) / (Nr + 1) := by
          have : Nr * (Nr - 1) * (Nr + 2) * ε / (Nr + 1) =
              (Nr * (Nr - 1) / (Nr + 1)) * ((Nr + 2) * ε) := by ring
          linarith
        nlinarith
      · intro h
        have h1 : (Nr * (Nr - 1) / (Nr + 1)) * ((Nr + 2) * ε) ≤
            (Nr * (Nr - 1) / (Nr + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hfac.le
        have h2 : Nr * (Nr - 1) * (Nr + 2) * ε / (Nr + 1) =
            (Nr * (Nr - 1) / (Nr + 1)) * ((Nr + 2) * ε) := by ring
        linarith
    exact ⟨hconc, hthresh, hevals⟩

end QuantumPairMarginals.PPTAndKernel
