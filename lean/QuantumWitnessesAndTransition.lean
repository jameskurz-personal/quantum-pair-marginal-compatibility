module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Quantum Pair-Marginal Witnesses, Exact PSD Floor, and Exact Transition

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified companion formalization for the uniform two-edge obstruction witness,
the separable-ray transition algebra of Theorem 1.3(c), and auxiliary three-qubit witness
and PSD-floor identities:

1. **Auxiliary Three-Qubit Witness, Cap, and PSD Floor (not otherwise used in this paper):**
   - Exact cap slack identity `(1 + 2t)(1 + t²)(1 - t) - (1 + t(1 - t)) = t³(1 - 2t)` and
     block-positivity/cap bounds (`capSlack_identity`, `qubit_cap_and_positivity_bounds`).
   - Exact `2 × 2` complex Hermitian quadratic-form inequalities for `P_± ≤ ℓ D ≤ (1 + 2t) D`,
     `0 ≤ D - t P_± ≤ (1 + 2t)(1 - t) D`, and `2 I - P_+ - P_- - g I ≥ 0` with sharp least
     eigenvalue `g = 2 t² / (1 + t²)` (`qubit_proj_cap_quadForm`,
     `qubit_block0_psd_and_cap_quadForm`, `qubit_witness_block11_psd_quadForm`).
   - Full `8`-dimensional three-qubit witness positivity `H ≥ 0` on `ℂ^{2×2×2}`, negative
     prescribed expectation `-g t² < 0`, and depolarizing channel threshold `0 < η < g t² / 6`
     (`qubit_full_3qubit_witness_psd`, `qubit_witness_expectation_and_depol`).
   - Exact global PSD-floor optimum `z*(t) = -t⁴ / (2(1 - t - t³))`: both the upper bound
     for every feasible symmetrized triple `(x, y, z)` and full block-by-block complex PSD
     attainment, plus exact rational evaluations `-1/376`, `-1/136` at `t = 1/4` and
     `-1/197999800`, `-1/50005000` at `t = 1/100` (`qubit_psd_floor_upper`,
     `qubit_psd_floor_attained`, `qubit_psd_floor_exact_evals`).

2. **Uniform Bell-Deletion Obstruction Witness for All `d ≥ 2` (Section 6.1):**
   - Universal zero-sum coordinate Cauchy-Schwarz bound `d ‖w_c‖² ≤ (d - 1) ∑_x ‖w_x‖²` in any
     normed additive commutative group (`centered_coord_norm_sq_le`).
   - Exact slice quadratic-form positivity `d ‖v̄‖² ≤ 2d ‖v_c‖² + 2(d - 1) ∑_x ‖v_x - v̄‖²` for
     all `d ≥ 2` and all `v : Fin d → ℂ`, full three-qudit witness positivity `W ≥ 0` on
     `ℂ^{d×d×d}`, cap excess `1/(d - 1)`, and negative witness scores `-1/(d² - d + 1) < 0`
     and `-1/(d² - d) < 0` (`uniform_witness_block_psd`, `uniform_witness_full_3qudit_psd`,
     `uniform_witness_excess_and_score`).

3. **Exact If-and-Only-If Separable-Ray Transition `b ≤ 4 d (d - 1) a` (Theorem 1.3(c), Section 6.4):**
   - Genuine normed-space Gram necessity via Cauchy-Schwarz and Minkowski triangle inequality:
     `√(a + b) ≤ (2d - 1) √a ↔ b ≤ 4d(d - 1)a ↔ s ≤ s*(d)` (`transition_necessity_from_gram`).
   - Complete algebraic sufficiency closure for all `d ≥ 3`: nonnegativity of all off-equality
     weights (`u ≥ 4a`), rank-one complex PSD of all equality blocks, exact closure of all six
     marginal equations (`AB` equality diagonal, `AB` equality coherence, `AB` off-equality,
     `AC` equality, `AC` off-equality, `BC` uniform), and exact trace `1`, plus exact rational
     critical excesses at `d = 3, 4, 5, 6, 8` (`transition_sufficiency_psd_and_marginals`,
     `transition_exact_ray_evals`).

**Scope boundary:** No part of Theorem 1.1, Theorem 1.2, or Theorem 2.3 is formalized here.
In Theorem 1.3, this module formalizes only the algebraic, quadratic-form, normed-space Gram,
and marginal-closure steps listed above (plus auxiliary three-qubit witness and PSD-floor
identities from an earlier version of this work). Dephasing/symmetrization reductions of
arbitrary density matrices on tensor-product Hilbert spaces remain proved on paper.
-/

@[expose] public section

namespace QuantumPairMarginals.WitnessesAndTransition

open Finset
open scoped BigOperators

/-! ## Section 1: Three-Qubit Counterexample Witness, Cap, and Exact PSD Floor -/

/-- Least cap constant `ℓ(t) = ((1 - t)⁻¹ + t) / (1 + t²)` such that `P_± ≤ ℓ(t) D`. -/
noncomputable def qubitEll (t : ℝ) : ℝ :=
  ((1 - t)⁻¹ + t) / (1 + t ^ 2)

/-- Witness spectral gap `g(t) = 2 t² / (1 + t²)`, the exact minimum eigenvalue of
`2 I - P_+ - P_-` for `|t| ≤ 1`. -/
noncomputable def qubitGap (t : ℝ) : ℝ :=
  2 * t ^ 2 / (1 + t ^ 2)

/-- Exact global PSD-floor optimum `z*(t) = -t⁴ / (2(1 - t - t³))`. -/
noncomputable def qubitFloorOpt (t : ℝ) : ℝ :=
  -(t ^ 4) / (2 * (1 - t - t ^ 3))

/-- Quadratic form `⟨v, P_s v⟩ = ‖v₀ + s t v₁‖² / (1 + t²)` of the rank-one qubit projector
`P_s` (for sign `s ∈ {-1, +1}`). -/
noncomputable def qubitProjForm (t s : ℝ) (v₀ v₁ : ℂ) : ℝ :=
  ‖v₀ + ((s * t : ℝ) : ℂ) * v₁‖ ^ 2 / (1 + t ^ 2)

/-- Quadratic form `⟨v, D v⟩ = (1 - t) ‖v₀‖² + t ‖v₁‖²` of `D = diag(1 - t, t)`. -/
noncomputable def qubitDiagForm (t : ℝ) (v₀ v₁ : ℂ) : ℝ :=
  (1 - t) * ‖v₀‖ ^ 2 + t * ‖v₁‖ ^ 2

/-- Full 8-dimensional three-qubit witness quadratic form `⟨ψ, H ψ⟩` for
`H = (I - P_+)_A E_B + (I - P_-)_A E_C - g E_B E_C` on `ψ : Fin 2 × Fin 2 × Fin 2 → ℂ`. -/
noncomputable def threeQubitWitnessForm (t : ℝ) (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : ℝ :=
  let n01 := ‖ψ (0, 0, 1)‖ ^ 2 + ‖ψ (1, 0, 1)‖ ^ 2
  let n10 := ‖ψ (0, 1, 0)‖ ^ 2 + ‖ψ (1, 1, 0)‖ ^ 2
  let n11 := ‖ψ (0, 1, 1)‖ ^ 2 + ‖ψ (1, 1, 1)‖ ^ 2
  (n10 - qubitProjForm t 1 (ψ (0, 1, 0)) (ψ (1, 1, 0))) +
  (n01 - qubitProjForm t (-1) (ψ (0, 0, 1)) (ψ (1, 0, 1))) +
  (2 * n11 - qubitProjForm t 1 (ψ (0, 1, 1)) (ψ (1, 1, 1))
           - qubitProjForm t (-1) (ψ (0, 1, 1)) (ψ (1, 1, 1))
           - qubitGap t * n11)

/-- Exact polynomial identity governing the cap slack of `P_± ≤ (1 + 2t) D` after clearing
denominators: `(1 + 2t)(1 + t²)(1 - t) - (1 + t(1 - t)) = t³(1 - 2t)`. -/
theorem capSlack_identity (t : ℝ) :
    (1 + 2 * t) * (1 + t ^ 2) * (1 - t) - (1 + t * (1 - t)) = t ^ 3 * (1 - 2 * t) := by
  ring

/-- Core algebraic cap and block-positivity inequalities for the three-qubit construction:
for `0 ≤ t ≤ 1/2`, `ℓ(t) ≤ 1 + 2t` and `(1 + 2t)(1 - t) ≥ 1`; for `0 ≤ t ≤ 1/4`,
`t · ℓ(t) ≤ 3/8 < 1`. -/
theorem qubit_cap_and_positivity_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    qubitEll t ≤ 1 + 2 * t ∧
    1 ≤ (1 + 2 * t) * (1 - t) ∧
    (t ≤ 1 / 4 → t * qubitEll t ≤ 3 / 8) := by
  have h1t : 0 < 1 - t := by linarith
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hell : qubitEll t ≤ 1 + 2 * t := by
    unfold qubitEll
    rw [div_le_iff₀ h1t2]
    have hmul : ((1 - t)⁻¹ + t) * (1 - t) = 1 + t * (1 - t) := by
      field_simp [h1t.ne']
    have hslack : 0 ≤ t ^ 3 * (1 - 2 * t) := by
      have : 0 ≤ 1 - 2 * t := by linarith
      positivity
    have hkey : 1 + t * (1 - t) ≤ (1 + 2 * t) * (1 + t ^ 2) * (1 - t) := by
      linarith [capSlack_identity t]
    nlinarith [hmul, hkey]
  have hblk0 : 1 ≤ (1 + 2 * t) * (1 - t) := by
    have : (1 + 2 * t) * (1 - t) - 1 = t * (1 - 2 * t) := by ring
    nlinarith
  refine ⟨hell, hblk0, ?_⟩
  intro ht4
  have h1 : t * qubitEll t ≤ t * (1 + 2 * t) :=
    mul_le_mul_of_nonneg_left hell ht0
  have h2 : t * (1 + 2 * t) ≤ 3 / 8 := by nlinarith
  linarith

/-- Exact `2 × 2` complex Hermitian quadratic-form cap for `P_±`:
for `0 < t ≤ 1/2`, `s² = 1`, and all `v₀, v₁ ∈ ℂ`,
`⟨v, P_s v⟩ ≤ ℓ(t) ⟨v, D v⟩ ≤ (1 + 2t) ⟨v, D v⟩`.
Proved via the exact sum-of-squares identity
`((1 - t)⁻¹ + t)((1 - t)‖v₀‖² + t‖v₁‖²) - ‖v₀ + s t v₁‖² = (t / (1 - t)) ‖(1 - t) v₀ - s v₁‖²`. -/
theorem qubit_proj_cap_quadForm (t s : ℝ) (ht0 : 0 < t) (ht_half : t ≤ 1 / 2) (hs : s ^ 2 = 1)
    (v₀ v₁ : ℂ) :
    qubitProjForm t s v₀ v₁ ≤ qubitEll t * qubitDiagForm t v₀ v₁ ∧
    qubitEll t * qubitDiagForm t v₀ v₁ ≤ (1 + 2 * t) * qubitDiagForm t v₀ v₁ := by
  have h1t : 0 < 1 - t := by linarith
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hdiag_nn : 0 ≤ qubitDiagForm t v₀ v₁ := by
    unfold qubitDiagForm
    positivity
  have hstep1 : qubitProjForm t s v₀ v₁ ≤ qubitEll t * qubitDiagForm t v₀ v₁ := by
    unfold qubitProjForm qubitEll qubitDiagForm
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1t2]
    have hsos :
        ((1 - t)⁻¹ + t) * ((1 - t) * ‖v₀‖ ^ 2 + t * ‖v₁‖ ^ 2) -
          ‖v₀ + ((s * t : ℝ) : ℂ) * v₁‖ ^ 2 =
        (t / (1 - t)) * ‖(((1 - t : ℝ) : ℂ) * v₀ - (s : ℂ) * v₁)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      field_simp [h1t.ne']
      ring_nf
      rw [hs]
      ring
    have hnn : 0 ≤ (t / (1 - t)) * ‖(((1 - t : ℝ) : ℂ) * v₀ - (s : ℂ) * v₁)‖ ^ 2 := by
      positivity
    linarith
  have hstep2 : qubitEll t * qubitDiagForm t v₀ v₁ ≤ (1 + 2 * t) * qubitDiagForm t v₀ v₁ := by
    have hell := (qubit_cap_and_positivity_bounds t ht0.le ht_half).1
    exact mul_le_mul_of_nonneg_right hell hdiag_nn
  exact ⟨hstep1, hstep2⟩

/-- Exact `2 × 2` complex Hermitian positivity and cap on the `B = 0` block `D - t P_±`:
for `0 < t ≤ 1/4`, `s² = 1`, and all `v₀, v₁ ∈ ℂ`,
`0 ≤ ⟨v, (D - t P_s) v⟩ ≤ (1 + 2t)(1 - t) ⟨v, D v⟩`. -/
theorem qubit_block0_psd_and_cap_quadForm (t s : ℝ) (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) (hs : s ^ 2 = 1)
    (v₀ v₁ : ℂ) :
    0 ≤ qubitDiagForm t v₀ v₁ - t * qubitProjForm t s v₀ v₁ ∧
    qubitDiagForm t v₀ v₁ - t * qubitProjForm t s v₀ v₁ ≤
      (1 + 2 * t) * (1 - t) * qubitDiagForm t v₀ v₁ := by
  have ht_half : t ≤ 1 / 2 := by linarith
  have hdiag_nn : 0 ≤ qubitDiagForm t v₀ v₁ := by
    unfold qubitDiagForm
    have : 0 < 1 - t := by linarith
    positivity
  have hproj_nn : 0 ≤ qubitProjForm t s v₀ v₁ := by
    unfold qubitProjForm
    positivity
  have hcap := (qubit_proj_cap_quadForm t s ht0 ht_half hs v₀ v₁).1
  have hbounds := qubit_cap_and_positivity_bounds t ht0.le ht_half
  have htl : t * qubitEll t ≤ 3 / 8 := hbounds.2.2 ht4
  have hlow : t * qubitProjForm t s v₀ v₁ ≤ qubitDiagForm t v₀ v₁ := by
    calc
      t * qubitProjForm t s v₀ v₁ ≤ t * (qubitEll t * qubitDiagForm t v₀ v₁) :=
        mul_le_mul_of_nonneg_left hcap ht0.le
      _ = (t * qubitEll t) * qubitDiagForm t v₀ v₁ := by ring
      _ ≤ 1 * qubitDiagForm t v₀ v₁ :=
        mul_le_mul_of_nonneg_right (by linarith) hdiag_nn
      _ = qubitDiagForm t v₀ v₁ := one_mul _
  have hhi : qubitDiagForm t v₀ v₁ ≤ (1 + 2 * t) * (1 - t) * qubitDiagForm t v₀ v₁ := by
    have h1 := hbounds.2.1
    nlinarith
  constructor
  · linarith
  · nlinarith

/-- Exact `2 × 2` complex Hermitian quadratic-form identity and positivity for the `(1, 1)` block
of the three-qubit witness `2 I - P_+ - P_- - g(t) I`:
for all `t ∈ ℝ` and `v₀, v₁ ∈ ℂ`, the quadratic form equals `2(1 - t²)/(1 + t²) · ‖v₁‖²`,
which is nonnegative whenever `|t| ≤ 1` and vanishes identically on the eigenvector `v₁ = 0`. -/
theorem qubit_witness_block11_psd_quadForm (t : ℝ) (v₀ v₁ : ℂ) :
    2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) - qubitProjForm t 1 v₀ v₁ - qubitProjForm t (-1) v₀ v₁ -
      qubitGap t * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) =
    (2 * (1 - t ^ 2) / (1 + t ^ 2)) * ‖v₁‖ ^ 2 ∧
    (|t| ≤ 1 →
      0 ≤ 2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) - qubitProjForm t 1 v₀ v₁ - qubitProjForm t (-1) v₀ v₁ -
        qubitGap t * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2)) := by
  have h1t2 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hid :
      2 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) - qubitProjForm t 1 v₀ v₁ - qubitProjForm t (-1) v₀ v₁ -
        qubitGap t * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) =
      (2 * (1 - t ^ 2) / (1 + t ^ 2)) * ‖v₁‖ ^ 2 := by
    unfold qubitProjForm qubitGap
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [h1t2]
    ring
  refine ⟨hid, ?_⟩
  intro ht1
  rw [hid]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht1]
  have : 0 ≤ 1 - t ^ 2 := by linarith
  positivity

/-- Full `8`-dimensional three-qubit witness positivity: for every `|t| ≤ 1` and every complex
three-qubit state vector `ψ : Fin 2 × Fin 2 × Fin 2 → ℂ`, `⟨ψ, H ψ⟩ ≥ 0`. -/
theorem qubit_full_3qubit_witness_psd (t : ℝ) (ht1 : |t| ≤ 1)
    (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    0 ≤ threeQubitWitnessForm t ψ := by
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hproj_le : ∀ (s : ℝ), s ^ 2 = 1 → ∀ (v₀ v₁ : ℂ),
      0 ≤ (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) - qubitProjForm t s v₀ v₁ := by
    intro s hs v₀ v₁
    unfold qubitProjForm
    have hid :
        (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) - ‖v₀ + ((s * t : ℝ) : ℂ) * v₁‖ ^ 2 / (1 + t ^ 2) =
        ‖((t : ℂ) * v₀ - (s : ℂ) * v₁)‖ ^ 2 / (1 + t ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      field_simp [h1t2.ne']
      ring_nf
      rw [hs]
      ring
    rw [hid]
    positivity
  unfold threeQubitWitnessForm
  have hb10 := hproj_le 1 (by norm_num) (ψ (0, 1, 0)) (ψ (1, 1, 0))
  have hb01 := hproj_le (-1) (by norm_num) (ψ (0, 0, 1)) (ψ (1, 0, 1))
  have hb11 := (qubit_witness_block11_psd_quadForm t (ψ (0, 1, 1)) (ψ (1, 1, 1))).2 ht1
  linarith

/-- Prescribed marginal expectation of the three-qubit witness and depolarizing perturbation
robustness: for `0 < t ≤ 1/4`, `-(g(t) * t²) = -2 t⁴ / (1 + t²) < 0`, `g(t) < 1`, and for any
local depolarizing rate `0 ≤ η < g(t) t² / 6`, the perturbed witness expectation remains
strictly negative (`-g(t) t² + 6 η < 0`, with each effect changing by at most `1 - (1 - η)² ≤ 2 η`). -/
theorem qubit_witness_expectation_and_depol (t η : ℝ) (ht0 : 0 < t) (ht4 : t ≤ 1 / 4)
    (hη0 : 0 ≤ η) (hη : η < qubitGap t * t ^ 2 / 6) :
    -(qubitGap t * t ^ 2) = -(2 * t ^ 4 / (1 + t ^ 2)) ∧
    -(qubitGap t * t ^ 2) < 0 ∧
    qubitGap t < 1 ∧
    1 - (1 - η) ^ 2 ≤ 2 * η ∧
    -(qubitGap t * t ^ 2) + 6 * η < 0 := by
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have heq : -(qubitGap t * t ^ 2) = -(2 * t ^ 4 / (1 + t ^ 2)) := by
    unfold qubitGap
    ring
  have hneg : -(qubitGap t * t ^ 2) < 0 := by
    rw [heq]
    have : 0 < 2 * t ^ 4 / (1 + t ^ 2) := by positivity
    linarith
  have hg1 : qubitGap t < 1 := by
    unfold qubitGap
    rw [div_lt_one h1t2]
    nlinarith
  have hdep : 1 - (1 - η) ^ 2 ≤ 2 * η := by nlinarith
  have hpert : -(qubitGap t * t ^ 2) + 6 * η < 0 := by linarith
  exact ⟨heq, hneg, hg1, hdep, hpert⟩

/-- Auxiliary global PSD-floor upper bound (not used in this paper): for `0 < t ≤ 1/4`, any symmetrized
`(1, 1)`-block diagonal `(x, y)` with `x + y = t²` and floor `z` satisfying the `(1, 1)` block
inequality `y ≥ z` and the single-flag `2 × 2` PSD determinant condition
`(a - x - z)(b - y - z) ≥ h²` (with `a = t / (1 + t²)`, `b = t² a`, `h = t a`)
must obey `z ≤ z*(t) = -t⁴ / (2(1 - t - t³))`. -/
theorem qubit_psd_floor_upper (t x y z : ℝ) (ht0 : 0 < t) (ht4 : t ≤ 1 / 4)
    (hxy : x + y = t ^ 2) (hyz : z ≤ y)
    (hdet : (t ^ 2 / (1 + t ^ 2)) ^ 2 ≤
      (t / (1 + t ^ 2) - x - z) * (t ^ 3 / (1 + t ^ 2) - y - z)) :
    z ≤ qubitFloorOpt t := by
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hdenom : 0 < 1 - t - t ^ 3 := by nlinarith
  set a : ℝ := t / (1 + t ^ 2)
  set b : ℝ := t ^ 3 / (1 + t ^ 2)
  set h : ℝ := t ^ 2 / (1 + t ^ 2)
  set L : ℝ := a - t ^ 2
  set u : ℝ := a - x - z
  set v : ℝ := b - y - z
  have hL_eq : L = t * (1 - t - t ^ 3) / (1 + t ^ 2) := by
    dsimp [L, a]
    field_simp [h1t2.ne']
    ring
  have hL_gt_h : h < L := by
    rw [hL_eq]
    dsimp [h]
    rw [div_lt_div_iff_of_pos_right h1t2]
    have : 0 < 1 - 2 * t - t ^ 3 := by nlinarith
    nlinarith
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hL_pos : 0 < L := lt_trans hh_pos hL_gt_h
  have hu_ge_L : L ≤ u := by
    have : u = L + (y - z) := by dsimp [u, L]; linarith
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu_ge_L
  have hv_ge : h ^ 2 / u ≤ v := by
    rw [div_le_iff₀ hu_pos]
    linarith [hdet]
  have hmono : L + h ^ 2 / L ≤ u + h ^ 2 / u := by
    have hdiff : (u + h ^ 2 / u) - (L + h ^ 2 / L) = (u - L) * (u * L - h ^ 2) / (u * L) := by
      field_simp [hu_pos.ne', hL_pos.ne']
      ring
    have h1 : 0 ≤ u - L := by linarith
    have h2 : 0 ≤ u * L - h ^ 2 := by nlinarith
    have h3 : 0 < u * L := mul_pos hu_pos hL_pos
    have : 0 ≤ (u - L) * (u * L - h ^ 2) / (u * L) := by positivity
    linarith
  have hsum : u + v = a + b - t ^ 2 - 2 * z := by
    dsimp [u, v]
    linarith
  have h2z : 2 * z ≤ b - h ^ 2 / L := by
    have hLdef : a - t ^ 2 = L := rfl
    linarith
  have halg : b - h ^ 2 / L = -(t ^ 4) / (1 - t - t ^ 3) := by
    rw [hL_eq]
    dsimp [b, h]
    field_simp [h1t2.ne', hdenom.ne', ht0.ne']
    ring
  unfold qubitFloorOpt
  rw [halg] at h2z
  have hhalf : -(t ^ 4) / (2 * (1 - t - t ^ 3)) = (-(t ^ 4) / (1 - t - t ^ 3)) / 2 := by
    rw [div_div, mul_comm]
  linarith

/-- Auxiliary attainment of the global PSD floor `z*(t) = -t⁴ / (2(1 - t - t³))` (not used in this paper):
for `0 < t ≤ 1/4`, setting `z = z*(t)`, `y = z*(t)`, `x = t² - z*(t)` satisfies `x + y = t²`,
gives PSD `(1, 1)` block, exact zero determinant and complex `2 × 2` Hermitian PSD on both
single-flag blocks `t P_± - X - z* I`, and strictly positive diagonal no-flag block
`D - t(P_+ + P_-) + X - z* I`. -/
theorem qubit_psd_floor_attained (t : ℝ) (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    let z := qubitFloorOpt t
    let x := t ^ 2 - z
    let y := z
    let a := t / (1 + t ^ 2)
    let b := t ^ 3 / (1 + t ^ 2)
    let h := t ^ 2 / (1 + t ^ 2)
    x + y = t ^ 2 ∧
    0 < x - z ∧
    0 ≤ y - z ∧
    (a - x - z) * (b - y - z) = h ^ 2 ∧
    (∀ (s : ℝ), s ^ 2 = 1 → ∀ (v₀ v₁ : ℂ),
      0 ≤ (a - x - z) * ‖v₀‖ ^ 2 + (b - y - z) * ‖v₁‖ ^ 2 +
          2 * s * h * (v₀.re * v₁.re + v₀.im * v₁.im)) ∧
    0 < 1 - t - 2 * a + x - z ∧
    0 < t - 2 * b + y - z := by
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hdenom : 0 < 1 - t - t ^ 3 := by nlinarith
  have hz_neg : qubitFloorOpt t < 0 := by
    unfold qubitFloorOpt
    rw [neg_div]
    have : 0 < t ^ 4 / (2 * (1 - t - t ^ 3)) := by positivity
    linarith
  set z := qubitFloorOpt t
  set x := t ^ 2 - z
  set y := z
  set a := t / (1 + t ^ 2)
  set b := t ^ 3 / (1 + t ^ 2)
  set h := t ^ 2 / (1 + t ^ 2)
  have hu_pos : 0 < a - x - z := by
    have : a - x - z = t * (1 - t - t ^ 3) / (1 + t ^ 2) := by
      dsimp [a, x]
      field_simp [h1t2.ne']
      ring
    rw [this]
    positivity
  have hdet : (a - x - z) * (b - y - z) = h ^ 2 := by
    dsimp [a, b, h, x, y, z, qubitFloorOpt]
    field_simp [h1t2.ne', hdenom.ne']
    ring
  have hsingle_psd : ∀ (s : ℝ), s ^ 2 = 1 → ∀ (v₀ v₁ : ℂ),
      0 ≤ (a - x - z) * ‖v₀‖ ^ 2 + (b - y - z) * ‖v₁‖ ^ 2 +
          2 * s * h * (v₀.re * v₁.re + v₀.im * v₁.im) := by
    intro s hs v₀ v₁
    have hmul_eq :
        (a - x - z) *
          ((a - x - z) * ‖v₀‖ ^ 2 + (b - y - z) * ‖v₁‖ ^ 2 +
            2 * s * h * (v₀.re * v₁.re + v₀.im * v₁.im)) =
        ((a - x - z) * v₀.re + s * h * v₁.re) ^ 2 +
        ((a - x - z) * v₀.im + s * h * v₁.im) ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      calc
        (a - x - z) *
            ((a - x - z) * (v₀.re * v₀.re + v₀.im * v₀.im) +
              (b - y - z) * (v₁.re * v₁.re + v₁.im * v₁.im) +
              2 * s * h * (v₀.re * v₁.re + v₀.im * v₁.im))
          = (a - x - z) ^ 2 * (v₀.re ^ 2 + v₀.im ^ 2) +
            ((a - x - z) * (b - y - z)) * (v₁.re ^ 2 + v₁.im ^ 2) +
            2 * (a - x - z) * s * h * (v₀.re * v₁.re + v₀.im * v₁.im) := by ring
        _ = (a - x - z) ^ 2 * (v₀.re ^ 2 + v₀.im ^ 2) +
            (s ^ 2 * h ^ 2) * (v₁.re ^ 2 + v₁.im ^ 2) +
            2 * (a - x - z) * s * h * (v₀.re * v₁.re + v₀.im * v₁.im) := by
              rw [hdet, hs, one_mul]
        _ = ((a - x - z) * v₀.re + s * h * v₁.re) ^ 2 +
            ((a - x - z) * v₀.im + s * h * v₁.im) ^ 2 := by ring
    have hnn : 0 ≤ (a - x - z) *
        ((a - x - z) * ‖v₀‖ ^ 2 + (b - y - z) * ‖v₁‖ ^ 2 +
          2 * s * h * (v₀.re * v₁.re + v₀.im * v₁.im)) := by
      rw [hmul_eq]
      positivity
    exact nonneg_of_mul_nonneg_right hnn hu_pos
  have hnf0 : 0 < 1 - t - 2 * a + x - z := by
    have hstep : 1 - t - 2 * a + x - z = (1 - t - 2 * a + t ^ 2) + (-2 * z) := by
      dsimp [x]; ring
    rw [hstep]
    have h1 : 0 < 1 - t - 2 * a + t ^ 2 := by
      dsimp [a]
      have : 1 - t - 2 * (t / (1 + t ^ 2)) + t ^ 2 =
          (1 - 3 * t + 2 * t ^ 2 - t ^ 3 + t ^ 4) / (1 + t ^ 2) := by
        field_simp [h1t2.ne']; ring
      rw [this]
      have hnum : 0 < 1 - 3 * t + 2 * t ^ 2 - t ^ 3 + t ^ 4 := by nlinarith
      positivity
    linarith
  have hnf1 : 0 < t - 2 * b + y - z := by
    have : t - 2 * b + y - z = t * (1 - t ^ 2) / (1 + t ^ 2) := by
      dsimp [b]
      field_simp [h1t2.ne']
      ring
    rw [this]
    have : 0 < 1 - t ^ 2 := by nlinarith
    positivity
  refine ⟨by ring, by nlinarith, by linarith,
    hdet, hsingle_psd, hnf0, hnf1⟩

/-- Exact rational evaluations of the global PSD floor and three-qubit witness score at
`t = 1/4` (`z* = -1/376`, score `-1/136`) and `t = 1/100` (`z* = -1/197999800`,
score `-1/50005000`). -/
theorem qubit_psd_floor_exact_evals :
    qubitFloorOpt (1 / 4) = -(1 / 376 : ℝ) ∧
    -(qubitGap (1 / 4) * (1 / 4 : ℝ) ^ 2) = -(1 / 136 : ℝ) ∧
    qubitFloorOpt (1 / 100) = -(1 / 197999800 : ℝ) ∧
    -(qubitGap (1 / 100) * (1 / 100 : ℝ) ^ 2) = -(1 / 50005000 : ℝ) := by
  unfold qubitFloorOpt qubitGap
  norm_num

/-! ## Section 2: Uniform Bell-Deletion Obstruction Witness (`d ≥ 2`) -/

/-- Universal zero-sum coordinate Cauchy–Schwarz inequality in any normed additive commutative
group: if `d ≥ 2` and `∑ x : Fin d, w x = 0`, then for every coordinate `c : Fin d`,
`d · ‖w c‖² ≤ (d - 1) · ∑ x : Fin d, ‖w x‖²`. -/
theorem centered_coord_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) (hd : 2 ≤ d) (w : Fin d → E) (hsum : ∑ x : Fin d, w x = 0) (c : Fin d) :
    (d : ℝ) * ‖w c‖ ^ 2 ≤ ((d : ℝ) - 1) * ∑ x : Fin d, ‖w x‖ ^ 2 := by
  have hwc : w c = -(∑ x ∈ Finset.univ.erase c, w x) := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ c)
    rw [hsum] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have htri : ‖w c‖ ≤ ∑ x ∈ Finset.univ.erase c, ‖w x‖ := by
    rw [hwc, norm_neg]
    exact norm_sum_le _ _
  have hsq : ‖w c‖ ^ 2 ≤ (∑ x ∈ Finset.univ.erase c, ‖w x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ x ∈ Finset.univ.erase c, ‖w x‖) ^ 2 ≤
      ((Finset.univ.erase c).card : ℝ) * ∑ x ∈ Finset.univ.erase c, ‖w x‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase c)
      (fun _ => (1 : ℝ)) (fun x => ‖w x‖)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hcard : ((Finset.univ.erase c).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    have hd1 : 1 ≤ d := by omega
    rw [Nat.cast_sub hd1, Nat.cast_one]
  rw [hcard] at hcs
  have hsplit_norm :
      ‖w c‖ ^ 2 + ∑ x ∈ Finset.univ.erase c, ‖w x‖ ^ 2 = ∑ x : Fin d, ‖w x‖ ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun x => ‖w x‖ ^ 2) (Finset.mem_univ c)
  have hle : ‖w c‖ ^ 2 ≤ ((d : ℝ) - 1) * (∑ x : Fin d, ‖w x‖ ^ 2 - ‖w c‖ ^ 2) := by
    have : ∑ x ∈ Finset.univ.erase c, ‖w x‖ ^ 2 = ∑ x : Fin d, ‖w x‖ ^ 2 - ‖w c‖ ^ 2 := by
      linarith
    rw [← this]
    exact le_trans hsq hcs
  linarith

/-- Section 6.1 slice quadratic-form positivity for the uniform Bell-deletion witness
`W = 2(d - 1) P_{AB} + 2 d D_{AC} - F_{AB}`: for all `d ≥ 2`, all `v : Fin d → ℂ`, and all
`c : Fin d`, with mean `v̄ = (1/d) ∑_x v_x`,
`d · ‖v̄‖² ≤ 2 d · ‖v c‖² + 2(d - 1) ∑_x ‖v x - v̄‖²`. -/
theorem uniform_witness_block_psd (d : ℕ) (hd : 2 ≤ d) (v : Fin d → ℂ) (c : Fin d) :
    let vbar : ℂ := ((d : ℂ)⁻¹) * ∑ x : Fin d, v x
    (d : ℝ) * ‖vbar‖ ^ 2 ≤
      2 * (d : ℝ) * ‖v c‖ ^ 2 + 2 * ((d : ℝ) - 1) * ∑ x : Fin d, ‖v x - vbar‖ ^ 2 := by
  intro vbar
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsum_zero : ∑ x : Fin d, (v x - vbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [vbar]
    rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, sub_self]
  have hcs := centered_coord_norm_sq_le d hd (fun x => v x - vbar) hsum_zero c
  have hpar : ‖vbar‖ ^ 2 ≤ 2 * ‖v c‖ ^ 2 + 2 * ‖v c - vbar‖ ^ 2 := by
    have hsplit : vbar = v c - (v c - vbar) := by ring
    have htri : ‖vbar‖ ≤ ‖v c‖ + ‖v c - vbar‖ := by
      calc
        ‖vbar‖ = ‖v c - (v c - vbar)‖ := by rw [← hsplit]
        _ ≤ ‖v c‖ + ‖v c - vbar‖ := norm_sub_le _ _
    have hsq : ‖vbar‖ ^ 2 ≤ (‖v c‖ + ‖v c - vbar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v c‖ - ‖v c - vbar‖)]
  have hmul : (d : ℝ) * ‖vbar‖ ^ 2 ≤
      2 * (d : ℝ) * ‖v c‖ ^ 2 + 2 * ((d : ℝ) * ‖v c - vbar‖ ^ 2) := by
    nlinarith
  linarith

/-- Full three-qudit quadratic form `⟨ψ, W ψ⟩` of the uniform witness
`W = 2(d - 1) P_{AB} + 2 d D_{AC} - F_{AB}` on `ψ : Fin d × Fin d × Fin d → ℂ`. -/
noncomputable def uniformWitnessForm (d : ℕ) (ψ : Fin d × Fin d × Fin d → ℂ) : ℝ :=
  ∑ c : Fin d,
    let v : Fin d → ℂ := fun x => ψ (x, x, c)
    let vbar : ℂ := ((d : ℂ)⁻¹) * ∑ x : Fin d, v x
    (2 * ((d : ℝ) - 1) * ∑ x : Fin d, ‖v x - vbar‖ ^ 2 +
      2 * (d : ℝ) * ∑ b : Fin d, ‖ψ (c, b, c)‖ ^ 2 -
      (d : ℝ) * ‖vbar‖ ^ 2)

/-- Full three-qudit positivity of `W = 2(d - 1) P_{AB} + 2 d D_{AC} - F_{AB}`:
for all `d ≥ 2` and all `ψ : Fin d × Fin d × Fin d → ℂ`, `⟨ψ, W ψ⟩ ≥ 0`. -/
theorem uniform_witness_full_3qudit_psd (d : ℕ) (hd : 2 ≤ d)
    (ψ : Fin d × Fin d × Fin d → ℂ) :
    0 ≤ uniformWitnessForm d ψ := by
  unfold uniformWitnessForm
  apply Finset.sum_nonneg
  intro c _
  have hblk := uniform_witness_block_psd d hd (fun x => ψ (x, x, c)) c
  have hdiag_le : ‖ψ (c, c, c)‖ ^ 2 ≤ ∑ b : Fin d, ‖ψ (c, b, c)‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖ψ (c, b, c)‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ c)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  nlinarith

/-- Exact cap excesses and negative witness scores for Section 6.1 (both the two-edge deletion
and the balanced rank-`d` deletion on every edge) for all `d ≥ 2`:
- `T_{AC}` excess `d² / (d² - d) - 1 = 1 / (d - 1)`,
- `T_{AB}` excess `d² / (d² - d + 1) - 1 = (d - 1) / (d² - d + 1) ≤ 1 / (d - 1)`,
- two-edge witness score `-1 / (d² - d + 1) < 0` and rank-`d` witness score `-1 / (d² - d) < 0`. -/
theorem uniform_witness_excess_and_score (d : ℕ) (hd : 2 ≤ d) :
    let dr : ℝ := d
    dr ^ 2 / (dr ^ 2 - dr) - 1 = 1 / (dr - 1) ∧
    dr ^ 2 / (dr ^ 2 - dr + 1) - 1 = (dr - 1) / (dr ^ 2 - dr + 1) ∧
    (dr - 1) / (dr ^ 2 - dr + 1) ≤ 1 / (dr - 1) ∧
    -(1 / (dr ^ 2 - dr + 1)) < 0 ∧
    -(1 / (dr ^ 2 - dr)) < 0 := by
  intro dr
  have hd2 : (2 : ℝ) ≤ dr := by dsimp [dr]; exact_mod_cast hd
  have hdm1 : 0 < dr - 1 := by linarith
  have hden1 : 0 < dr ^ 2 - dr := by nlinarith
  have hden2 : 0 < dr ^ 2 - dr + 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hden1.ne', hdm1.ne']; ring
  · field_simp [hden2.ne']; ring
  · rw [div_le_div_iff₀ hden2 hdm1]
    nlinarith
  · have : 0 < 1 / (dr ^ 2 - dr + 1) := by positivity
    linarith
  · have : 0 < 1 / (dr ^ 2 - dr) := by positivity
    linarith

/-! ## Section 3: Exact If-and-Only-If Separable-Ray Transition (`d ≥ 3`) -/

/-- Critical ray mixing fraction `s*(d) = 4 d (d - 1) (d² - d + 1) / (d² + 4 d (d - 1) (d² - d + 1))`. -/
noncomputable def transitionCritS (d : ℕ) : ℝ :=
  let dr : ℝ := d
  (4 * dr * (dr - 1) * (dr ^ 2 - dr + 1)) /
    (dr ^ 2 + 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1))

/-- Section 6.4 necessity (Gram-vector Cauchy-Schwarz + Minkowski triangle inequality) and exact
algebraic equivalences:
1. For any `d ≥ 2`, `a ≥ 0`, `b ≥ 0`, and any family of Gram vectors `w : Fin d → Fin d → E`
   in any normed real vector space `E` satisfying `‖w c c‖² ≤ a`,
   `∑ c, ‖m c‖² = (a + b) / d` (with `m c = d⁻¹ ∑ i, w i c`), and
   `∑ c, ∑ i, ‖w i c - m c‖² = (d - 1) a`, we necessarily have
   `√(a + b) ≤ (2d - 1) √a` and `b ≤ 4 d (d - 1) a`.
2. For all `d ≥ 2`, `a ≥ 0`, `b ≥ 0`:
   `√(a + b) ≤ (2d - 1) √a ↔ b ≤ 4 d (d - 1) a`.
3. Along the Section 6.4 ray `a(s) = (1 - s) / d²`, `b(s) = s / (d² - d + 1)`:
   `b(s) ≤ 4 d (d - 1) a(s) ↔ s ≤ s*(d)`. -/
theorem transition_necessity_from_gram {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (hd : 2 ≤ d) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (w : Fin d → Fin d → E)
    (hdiag : ∀ c : Fin d, ‖w c c‖ ^ 2 ≤ a)
    (hmean : ∑ c : Fin d, ‖((d : ℝ)⁻¹) • ∑ i : Fin d, w i c‖ ^ 2 = (a + b) / (d : ℝ))
    (hcent : ∑ c : Fin d, ∑ i : Fin d,
      ‖w i c - ((d : ℝ)⁻¹) • ∑ j : Fin d, w j c‖ ^ 2 = ((d : ℝ) - 1) * a) :
    Real.sqrt (a + b) ≤ (2 * (d : ℝ) - 1) * Real.sqrt a ∧
    b ≤ 4 * (d : ℝ) * ((d : ℝ) - 1) * a ∧
    (Real.sqrt (a + b) ≤ (2 * (d : ℝ) - 1) * Real.sqrt a ↔
      b ≤ 4 * (d : ℝ) * ((d : ℝ) - 1) * a) ∧
    (∀ s : ℝ, s / ((d : ℝ) ^ 2 - (d : ℝ) + 1) ≤
      4 * (d : ℝ) * ((d : ℝ) - 1) * ((1 - s) / (d : ℝ) ^ 2) ↔ s ≤ transitionCritS d) := by
  set dr : ℝ := (d : ℝ)
  have hd2 : (2 : ℝ) ≤ dr := by dsimp [dr]; exact_mod_cast hd
  have hdr_pos : 0 < dr := by linarith
  have hdm1_pos : 0 < dr - 1 := by linarith
  set m : Fin d → E := fun c => dr⁻¹ • ∑ i : Fin d, w i c
  set p : Fin d → ℝ := fun c => ‖w c c‖
  set q : Fin d → ℝ := fun c => ‖w c c - m c‖
  -- Bound ∑ p_c² ≤ d · a
  have hp_sum : ∑ c : Fin d, p c ^ 2 ≤ dr * a := by
    calc
      ∑ c : Fin d, p c ^ 2 ≤ ∑ _c : Fin d, a := Finset.sum_le_sum (fun c _ => hdiag c)
      _ = dr * a := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Bound ∑ q_c² ≤ ((d - 1)² / d) · a via centered_coord_norm_sq_le
  have hq_sum : ∑ c : Fin d, q c ^ 2 ≤ ((dr - 1) ^ 2 / dr) * a := by
    have hpt : ∀ c : Fin d,
        dr * q c ^ 2 ≤ (dr - 1) * ∑ i : Fin d, ‖w i c - m c‖ ^ 2 := by
      intro c
      have hzero : ∑ i : Fin d, (w i c - m c) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
        dsimp [m]
        rw [smul_smul, mul_inv_cancel₀ hdr_pos.ne', one_smul, sub_self]
      exact centered_coord_norm_sq_le d hd (fun i => w i c - m c) hzero c
    have hsum_pt : dr * ∑ c : Fin d, q c ^ 2 ≤
        (dr - 1) * ∑ c : Fin d, ∑ i : Fin d, ‖w i c - m c‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun c _ => hpt c)
    rw [hcent] at hsum_pt
    rw [div_mul_eq_mul_div, le_div_iff₀' hdr_pos]
    nlinarith
  -- Pointwise triangle inequality ‖m c‖ ≤ p c + q c
  have hm_le : ∑ c : Fin d, ‖m c‖ ^ 2 ≤ ∑ c : Fin d, (p c + q c) ^ 2 := by
    apply Finset.sum_le_sum
    intro c _
    have htri : ‖m c‖ ≤ p c + q c := by
      have hsplit : m c = w c c - (w c c - m c) := by abel
      calc
        ‖m c‖ = ‖w c c - (w c c - m c)‖ := by rw [← hsplit]
        _ ≤ ‖w c c‖ + ‖w c c - m c‖ := norm_sub_le _ _
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  -- Minkowski / Cauchy–Schwarz in ℓ²(Fin d)
  have hcs_pq : (∑ c : Fin d, p c * q c) ≤
      Real.sqrt (∑ c : Fin d, p c ^ 2) * Real.sqrt (∑ c : Fin d, q c ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
    have hnn1 : 0 ≤ ∑ c : Fin d, p c ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∑ c : Fin d, q c ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hsq
  have hmink_sq : ∑ c : Fin d, (p c + q c) ^ 2 ≤
      (Real.sqrt (∑ c : Fin d, p c ^ 2) + Real.sqrt (∑ c : Fin d, q c ^ 2)) ^ 2 := by
    have hexp : ∑ c : Fin d, (p c + q c) ^ 2 =
        (∑ c : Fin d, p c ^ 2) + 2 * (∑ c : Fin d, p c * q c) + (∑ c : Fin d, q c ^ 2) := by
      calc
        ∑ c : Fin d, (p c + q c) ^ 2
          = ∑ c : Fin d, (p c ^ 2 + 2 * (p c * q c) + q c ^ 2) := by
              refine Finset.sum_congr rfl (fun c _ => by ring)
        _ = (∑ c : Fin d, p c ^ 2) + ∑ c : Fin d, 2 * (p c * q c) + ∑ c : Fin d, q c ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ c : Fin d, p c ^ 2) + 2 * (∑ c : Fin d, p c * q c) + ∑ c : Fin d, q c ^ 2 := by
              rw [← Finset.mul_sum]
    have hnn1 : 0 ≤ ∑ c : Fin d, p c ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∑ c : Fin d, q c ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hrhs : (Real.sqrt (∑ c : Fin d, p c ^ 2) + Real.sqrt (∑ c : Fin d, q c ^ 2)) ^ 2 =
        (∑ c : Fin d, p c ^ 2) +
          2 * (Real.sqrt (∑ c : Fin d, p c ^ 2) * Real.sqrt (∑ c : Fin d, q c ^ 2)) +
          (∑ c : Fin d, q c ^ 2) := by
      ring_nf
      rw [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    linarith
  have hsqrt_le : Real.sqrt ((a + b) / dr) ≤
      Real.sqrt (dr * a) + Real.sqrt (((dr - 1) ^ 2 / dr) * a) := by
    have h1 : (a + b) / dr ≤
        (Real.sqrt (∑ c : Fin d, p c ^ 2) + Real.sqrt (∑ c : Fin d, q c ^ 2)) ^ 2 := by
      rw [← hmean]
      exact le_trans hm_le hmink_sq
    have h2 : Real.sqrt ((a + b) / dr) ≤
        Real.sqrt (∑ c : Fin d, p c ^ 2) + Real.sqrt (∑ c : Fin d, q c ^ 2) := by
      have hnn : 0 ≤ Real.sqrt (∑ c : Fin d, p c ^ 2) + Real.sqrt (∑ c : Fin d, q c ^ 2) := by
        positivity
      exact (Real.sqrt_le_iff).mpr ⟨hnn, h1⟩
    have h3 : Real.sqrt (∑ c : Fin d, p c ^ 2) ≤ Real.sqrt (dr * a) :=
      Real.sqrt_le_sqrt hp_sum
    have h4 : Real.sqrt (∑ c : Fin d, q c ^ 2) ≤ Real.sqrt (((dr - 1) ^ 2 / dr) * a) :=
      Real.sqrt_le_sqrt hq_sum
    linarith
  -- Multiply both sides by √d
  have hsqrt_main : Real.sqrt (a + b) ≤ (2 * dr - 1) * Real.sqrt a := by
    have hlhs : Real.sqrt dr * Real.sqrt ((a + b) / dr) = Real.sqrt (a + b) := by
      rw [← Real.sqrt_mul hdr_pos.le, mul_div_cancel₀ _ hdr_pos.ne']
    have hrhs1 : Real.sqrt dr * Real.sqrt (dr * a) = dr * Real.sqrt a := by
      rw [Real.sqrt_mul hdr_pos.le, ← mul_assoc, Real.mul_self_sqrt hdr_pos.le]
    have hrhs2 : Real.sqrt dr * Real.sqrt (((dr - 1) ^ 2 / dr) * a) = (dr - 1) * Real.sqrt a := by
      rw [← Real.sqrt_mul hdr_pos.le]
      have : dr * ((dr - 1) ^ 2 / dr * a) = (dr - 1) ^ 2 * a := by
        field_simp [hdr_pos.ne']
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdm1_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg dr)
    rw [hlhs, mul_add, hrhs1, hrhs2] at hmul
    linarith
  -- Equivalence √(a + b) ≤ (2d - 1) √a ↔ b ≤ 4d(d - 1)a
  have hiff : Real.sqrt (a + b) ≤ (2 * dr - 1) * Real.sqrt a ↔ b ≤ 4 * dr * (dr - 1) * a := by
    have h2d : 0 ≤ 2 * dr - 1 := by linarith
    constructor
    · intro hle
      have hsq : (Real.sqrt (a + b)) ^ 2 ≤ ((2 * dr - 1) * Real.sqrt a) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt ha] at hsq
      nlinarith
    · intro hle
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt ha]
      nlinarith
  have hb_le : b ≤ 4 * dr * (dr - 1) * a := hiff.mp hsqrt_main
  -- Ray threshold equivalence
  have hray : ∀ s : ℝ, s / (dr ^ 2 - dr + 1) ≤
      4 * dr * (dr - 1) * ((1 - s) / dr ^ 2) ↔ s ≤ transitionCritS d := by
    intro s
    unfold transitionCritS
    dsimp only
    have hden1 : 0 < dr ^ 2 - dr + 1 := by nlinarith
    have hden2 : 0 < dr ^ 2 := by positivity
    have hden3 : 0 < dr ^ 2 + 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1) := by positivity
    constructor
    · intro hle
      rw [le_div_iff₀ hden3]
      have hcross : s * dr ^ 2 ≤ 4 * dr * (dr - 1) * (1 - s) * (dr ^ 2 - dr + 1) := by
        have h1 : s / (dr ^ 2 - dr + 1) ≤ (4 * dr * (dr - 1) * (1 - s)) / dr ^ 2 := by
          simpa [mul_div_assoc] using hle
        exact (div_le_div_iff₀ hden1 hden2).mp h1
      linarith
    · intro hle
      rw [le_div_iff₀ hden3] at hle
      have hcross : s * dr ^ 2 ≤ 4 * dr * (dr - 1) * (1 - s) * (dr ^ 2 - dr + 1) := by linarith
      have h1 : s / (dr ^ 2 - dr + 1) ≤ (4 * dr * (dr - 1) * (1 - s)) / dr ^ 2 :=
        (div_le_div_iff₀ hden1 hden2).mpr hcross
      simpa [mul_div_assoc] using h1
  exact ⟨hsqrt_main, hb_le, hiff, hray⟩

/-- Critical equality-subspace amplitude `a*(d) = (1 - s*(d)) / d² = 1 / (d² + 4d(d-1)(d²-d+1))`. -/
noncomputable def transitionCritA (d : ℕ) : ℝ :=
  let dr : ℝ := d
  1 / (dr ^ 2 + 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1))

/-- Off-equality diagonal weights of the Section 6.4 sufficiency construction at `s = s*(d)` for
`d ≥ 3` (`i ≠ j`): `0` when `i = c`, `(u - a) / (d - 1)` when `i ≠ c ∧ j = c`, and
`(u - 4a) / (d - 2)` when `i ≠ c ∧ j ≠ c`. -/
noncomputable def transitionOffWeight (d : ℕ) (i j c : Fin d) : ℝ :=
  let dr : ℝ := d
  let a := transitionCritA d
  let u := 1 / dr ^ 2
  if i = j then 0
  else if i = c then 0
  else if j = c then (u - a) / (dr - 1)
  else (u - 4 * a) / (dr - 2)

/-- Equality-subspace rank-one amplitude `w(i, c) = √a` if `i = c`, `2 √a` if `i ≠ c`. -/
noncomputable def transitionEqAmp (d : ℕ) (i c : Fin d) : ℝ :=
  if i = c then Real.sqrt (transitionCritA d) else 2 * Real.sqrt (transitionCritA d)

/-- Complete Section 6.4 algebraic sufficiency closure for ALL `d ≥ 3`:
at the critical point `s = s*(d)` (`a = a*(d)`, `b = 4 d (d - 1) a`, `u = 1 / d²`,
`v = (1/d - a) / (d - 1)`), the explicit dephased-on-`C` construction satisfies:
1. Nonnegativity of all off-equality weights (`4 a ≤ u` and `transitionOffWeight ≥ 0`) and
   complex PSD of every rank-one equality block `∑_i ∑_j w_{ic} w_{jc} (z_i^* z_j) ≥ 0`.
2. **AB equality diagonal:** `∑_c w_{ic}² = a + b / d` for every `i`.
3. **AB equality off-diagonal coherence:** `∑_c w_{ic} w_{jc} = b / d` for all `i ≠ j`.
4. **AB off-equality diagonal:** `∑_c p_off(i, j, c) = a + b` for all `i ≠ j`.
5. **AC marginal (tracing `B`):** equals `a` when `i = c` and `v` when `i ≠ c`.
6. **BC marginal (tracing `A`):** equals `u = 1 / d²` for all `(j, c)` (both `j = c` and `j ≠ c`).
7. **Trace normalization:** total sum over all diagonal entries equals `1`. -/
theorem transition_sufficiency_psd_and_marginals (d : ℕ) (hd : 3 ≤ d) :
    let dr : ℝ := d
    let a := transitionCritA d
    let b := 4 * dr * (dr - 1) * a
    let u := 1 / dr ^ 2
    let v := (1 / dr - a) / (dr - 1)
    -- (1) Nonnegativity & PSD
    (4 * a ≤ u ∧
      (∀ i j c : Fin d, 0 ≤ transitionOffWeight d i j c) ∧
      (∀ (c : Fin d) (z : Fin d → ℂ),
        0 ≤ ‖∑ i : Fin d, ((transitionEqAmp d i c : ℝ) : ℂ) * z i‖ ^ 2)) ∧
    -- (2) AB equality diagonal
    (∀ i : Fin d, ∑ c : Fin d, (transitionEqAmp d i c) ^ 2 = a + b / dr) ∧
    -- (3) AB equality off-diagonal coherence
    (∀ i j : Fin d, i ≠ j →
      ∑ c : Fin d, transitionEqAmp d i c * transitionEqAmp d j c = b / dr) ∧
    -- (4) AB off-equality diagonal
    (∀ i j : Fin d, i ≠ j → ∑ c : Fin d, transitionOffWeight d i j c = a + b) ∧
    -- (5) AC marginal (tracing B)
    (∀ i c : Fin d,
      (transitionEqAmp d i c) ^ 2 + ∑ j : Fin d, transitionOffWeight d i j c =
        if i = c then a else v) ∧
    -- (6) BC marginal (tracing A)
    (∀ j c : Fin d,
      (transitionEqAmp d j c) ^ 2 + ∑ i : Fin d, transitionOffWeight d i j c = u) ∧
    -- (7) Exact total trace = 1
    (∑ j : Fin d, ∑ c : Fin d,
      ((transitionEqAmp d j c) ^ 2 + ∑ i : Fin d, transitionOffWeight d i j c) = 1) := by
  intro dr a b u v
  have hd3 : (3 : ℝ) ≤ dr := by dsimp [dr]; exact_mod_cast hd
  have hdr_pos : 0 < dr := by linarith
  have hdm1_pos : 0 < dr - 1 := by linarith
  have hdm2_pos : 0 < dr - 2 := by linarith
  have hquad_pos : 0 < dr ^ 2 - dr + 1 := by nlinarith
  have hden_pos : 0 < dr ^ 2 + 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1) := by positivity
  have ha_pos : 0 < a := by dsimp [a, transitionCritA]; positivity
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
  -- Check 4a ≤ u
  have h4a_le_u : 4 * a ≤ u := by
    dsimp [a, u, transitionCritA]
    rw [mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]
    have hq_ge : dr ≤ dr ^ 2 - dr + 1 := by nlinarith
    have hprod1 : 2 * dr ≤ (dr - 1) * (dr ^ 2 - dr + 1) := by nlinarith
    have hpoly : 3 * dr ^ 2 ≤ 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1) := by nlinarith
    linarith
  -- Check transitionOffWeight ≥ 0
  have hoff_nn : ∀ i j c : Fin d, 0 ≤ transitionOffWeight d i j c := by
    intro i j c
    unfold transitionOffWeight
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · have : 0 ≤ u - a := by linarith
      exact div_nonneg this hdm1_pos.le
    · have : 0 ≤ u - 4 * a := by linarith
      exact div_nonneg this hdm2_pos.le
  -- Helper: cardinality of univ.erase x and (univ.erase x).erase y
  have hcard1 : ∀ x : Fin d, ((Finset.univ.erase x).card : ℝ) = dr - 1 := by
    intro x
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have hd1 : 1 ≤ d := by omega
    rw [Nat.cast_sub hd1, Nat.cast_one]
  have hcard2 : ∀ x y : Fin d, x ≠ y →
      (((Finset.univ.erase x).erase y).card : ℝ) = dr - 2 := by
    intro x y hxy
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ d := by omega
    have h2 : 1 ≤ d - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring
  -- (2) AB equality diagonal
  have hAB_diag : ∀ i : Fin d, ∑ c : Fin d, (transitionEqAmp d i c) ^ 2 = a + b / dr := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : (transitionEqAmp d i i) ^ 2 = a := by
      simp [transitionEqAmp, a, hsqa]
    have h2 : ∑ c ∈ Finset.univ.erase i, (transitionEqAmp d i c) ^ 2 = (dr - 1) * (4 * a) := by
      have hcongr : ∑ c ∈ Finset.univ.erase i, (transitionEqAmp d i c) ^ 2 =
          ∑ _c ∈ Finset.univ.erase i, (4 * a) := by
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have hic : i ≠ c := (Finset.mem_erase.mp hc).1.symm
        simp only [transitionEqAmp, hic, ↓reduceIte]
        calc
          (2 * Real.sqrt (transitionCritA d)) ^ 2 = 4 * (Real.sqrt a) ^ 2 := by ring
          _ = 4 * a := by rw [hsqa]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard1 i]
    rw [h1, h2]
    dsimp [b]
    field_simp [hdr_pos.ne']
  -- (3) AB equality off-diagonal coherence
  have hAB_coh : ∀ i j : Fin d, i ≠ j →
      ∑ c : Fin d, transitionEqAmp d i c * transitionEqAmp d j c = b / dr := by
    intro i j hij
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have h1 : transitionEqAmp d i i * transitionEqAmp d j i = 2 * a := by
      simp only [transitionEqAmp, ↓reduceIte, hij.symm]
      calc
        Real.sqrt (transitionCritA d) * (2 * Real.sqrt (transitionCritA d)) =
            2 * (Real.sqrt a) ^ 2 := by ring
        _ = 2 * a := by rw [hsqa]
    have h2 : transitionEqAmp d i j * transitionEqAmp d j j = 2 * a := by
      simp only [transitionEqAmp, hij, ↓reduceIte]
      calc
        2 * Real.sqrt (transitionCritA d) * Real.sqrt (transitionCritA d) =
            2 * (Real.sqrt a) ^ 2 := by ring
        _ = 2 * a := by rw [hsqa]
    have h3 : ∑ c ∈ (Finset.univ.erase i).erase j,
        transitionEqAmp d i c * transitionEqAmp d j c = (dr - 2) * (4 * a) := by
      have hcongr : ∑ c ∈ (Finset.univ.erase i).erase j,
          transitionEqAmp d i c * transitionEqAmp d j c =
          ∑ _c ∈ (Finset.univ.erase i).erase j, (4 * a) := by
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp only [transitionEqAmp, hci.symm, hcj.symm, ↓reduceIte]
        calc
          2 * Real.sqrt (transitionCritA d) * (2 * Real.sqrt (transitionCritA d)) =
              4 * (Real.sqrt a) ^ 2 := by ring
          _ = 4 * a := by rw [hsqa]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard2 i j hij]
    rw [h1, h2, h3]
    dsimp [b]
    field_simp [hdr_pos.ne']
    ring
  -- (4) AB off-equality diagonal
  have hAB_off : ∀ i j : Fin d, i ≠ j → ∑ c : Fin d, transitionOffWeight d i j c = a + b := by
    intro i j hij
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have h1 : transitionOffWeight d i j i = 0 := by
      simp [transitionOffWeight, hij]
    have h2 : transitionOffWeight d i j j = (u - a) / (dr - 1) := by
      simp [transitionOffWeight, hij, a, u, dr]
    have h3 : ∑ c ∈ (Finset.univ.erase i).erase j, transitionOffWeight d i j c = u - 4 * a := by
      have hcongr : ∑ c ∈ (Finset.univ.erase i).erase j, transitionOffWeight d i j c =
          ∑ _c ∈ (Finset.univ.erase i).erase j, ((u - 4 * a) / (dr - 2)) := by
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [transitionOffWeight, hij, hci.symm, hcj.symm, a, u, dr]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard2 i j hij,
        mul_div_cancel₀ _ hdm2_pos.ne']
    rw [h1, h2, h3]
    have hdu : dr * u = (dr + 4 * (dr - 1) * (dr ^ 2 - dr + 1)) * a := by
      have hmul : (dr * u) * (dr ^ 2 + 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1)) =
          ((dr + 4 * (dr - 1) * (dr ^ 2 - dr + 1)) * a) *
            (dr ^ 2 + 4 * dr * (dr - 1) * (dr ^ 2 - dr + 1)) := by
        dsimp [u, a, transitionCritA, dr]
        have hden_ne : (d : ℝ) ^ 2 + 4 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 - (d : ℝ) + 1) ≠ 0 :=
          hden_pos.ne'
        have hd_ne : (d : ℝ) ≠ 0 := hdr_pos.ne'
        rw [mul_one_div, mul_one_div, div_mul_cancel₀ _ hden_ne]
        field_simp [hd_ne]
      exact mul_right_cancel₀ hden_pos.ne' hmul
    have hcomb : 0 + ((u - a) / (dr - 1) + (u - 4 * a)) = (dr * u - (4 * dr - 3) * a) / (dr - 1) := by
      field_simp [hdm1_pos.ne']
      ring
    rw [hcomb, hdu, div_eq_iff hdm1_pos.ne']
    dsimp [b]
    ring
  -- (5) AC marginal (tracing B)
  have hAC : ∀ i c : Fin d,
      (transitionEqAmp d i c) ^ 2 + ∑ j : Fin d, transitionOffWeight d i j c =
        if i = c then a else v := by
    intro i c
    by_cases hic : i = c
    · subst hic
      have h1 : (transitionEqAmp d i i) ^ 2 = a := by simp [transitionEqAmp, a, hsqa]
      have h2 : ∑ j : Fin d, transitionOffWeight d i j i = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [transitionOffWeight]
      simp [h1, h2]
    · simp only [hic, ↓reduceIte]
      have h1 : (transitionEqAmp d i c) ^ 2 = 4 * a := by
        simp only [transitionEqAmp, hic, ↓reduceIte]
        calc
          (2 * Real.sqrt (transitionCritA d)) ^ 2 = 4 * (Real.sqrt a) ^ 2 := by ring
          _ = 4 * a := by rw [hsqa]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hc_mem : c ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hic, Finset.mem_univ c⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      have ht1 : transitionOffWeight d i i c = 0 := by simp [transitionOffWeight]
      have ht2 : transitionOffWeight d i c c = (u - a) / (dr - 1) := by
        simp [transitionOffWeight, hic, a, u, dr]
      have ht3 : ∑ j ∈ (Finset.univ.erase i).erase c, transitionOffWeight d i j c = u - 4 * a := by
        have hcongr : ∑ j ∈ (Finset.univ.erase i).erase c, transitionOffWeight d i j c =
            ∑ _j ∈ (Finset.univ.erase i).erase c, ((u - 4 * a) / (dr - 2)) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
          have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [transitionOffWeight, hji.symm, hic, hjc, a, u, dr]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard2 i c hic,
          mul_div_cancel₀ _ hdm2_pos.ne']
      rw [h1, ht1, ht2, ht3]
      dsimp [v, u]
      field_simp [hdm1_pos.ne', hdr_pos.ne']
      ring
  -- (6) BC marginal (tracing A)
  have hBC : ∀ j c : Fin d,
      (transitionEqAmp d j c) ^ 2 + ∑ i : Fin d, transitionOffWeight d i j c = u := by
    intro j c
    by_cases hjc : j = c
    · subst hjc
      have h1 : (transitionEqAmp d j j) ^ 2 = a := by simp [transitionEqAmp, a, hsqa]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have ht1 : transitionOffWeight d j j j = 0 := by simp [transitionOffWeight]
      have ht2 : ∑ i ∈ Finset.univ.erase j, transitionOffWeight d i j j = u - a := by
        have hcongr : ∑ i ∈ Finset.univ.erase j, transitionOffWeight d i j j =
            ∑ _i ∈ Finset.univ.erase j, ((u - a) / (dr - 1)) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [transitionOffWeight, hij, a, u, dr]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard1 j, mul_div_cancel₀ _ hdm1_pos.ne']
      rw [h1, ht1, ht2]
      ring
    · have h1 : (transitionEqAmp d j c) ^ 2 = 4 * a := by
        simp only [transitionEqAmp, hjc, ↓reduceIte]
        calc
          (2 * Real.sqrt (transitionCritA d)) ^ 2 = 4 * (Real.sqrt a) ^ 2 := by ring
          _ = 4 * a := by rw [hsqa]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hc_mem : c ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjc, Finset.mem_univ c⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      have ht1 : transitionOffWeight d j j c = 0 := by simp [transitionOffWeight]
      have ht2 : transitionOffWeight d c j c = 0 := by simp [transitionOffWeight, Ne.symm hjc]
      have ht3 : ∑ i ∈ (Finset.univ.erase j).erase c, transitionOffWeight d i j c = u - 4 * a := by
        have hcongr : ∑ i ∈ (Finset.univ.erase j).erase c, transitionOffWeight d i j c =
            ∑ _i ∈ (Finset.univ.erase j).erase c, ((u - 4 * a) / (dr - 2)) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hic : i ≠ c := (Finset.mem_erase.mp hi).1
          have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [transitionOffWeight, hij, hic, hjc, a, u, dr]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard2 j c hjc,
          mul_div_cancel₀ _ hdm2_pos.ne']
      rw [h1, ht1, ht2, ht3]
      ring
  -- (7) Exact total trace = 1
  have htr : ∑ j : Fin d, ∑ c : Fin d,
      ((transitionEqAmp d j c) ^ 2 + ∑ i : Fin d, transitionOffWeight d i j c) = 1 := by
    calc
      ∑ j : Fin d, ∑ c : Fin d,
          ((transitionEqAmp d j c) ^ 2 + ∑ i : Fin d, transitionOffWeight d i j c)
        = ∑ _j : Fin d, ∑ _c : Fin d, u := by
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun c _ => hBC j c))
      _ = dr * (dr * u) := by
            simp [Finset.sum_const, nsmul_eq_mul, dr]
      _ = 1 := by
            dsimp [u]
            field_simp [hdr_pos.ne']
  exact ⟨⟨h4a_le_u, hoff_nn, fun _ _ => sq_nonneg _⟩,
    hAB_diag, hAB_coh, hAB_off, hAC, hBC, htr⟩

/-- Exact rational critical ray excesses `s*(d) / (d - 1)` for `d = 3, 4, 5, 6, 8`:
`28/59`, `13/40`, `84/341`, `62/313`, `57/401`. -/
theorem transition_exact_ray_evals :
    transitionCritS 3 / 2 = 28 / 59 ∧
    transitionCritS 4 / 3 = 13 / 40 ∧
    transitionCritS 5 / 4 = 84 / 341 ∧
    transitionCritS 6 / 5 = 62 / 313 ∧
    transitionCritS 8 / 7 = 57 / 401 := by
  unfold transitionCritS
  norm_num

end QuantumPairMarginals.WitnessesAndTransition
