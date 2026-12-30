module

public import QuantumWitnessesAndTransition
public import PPTThresholdAndKernelBounds

/-!
# Axiom and Signature Audit for `quantum-pair-marginal-compatibility`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Checks exact type signatures and axiom footprints for all 33 public theorem declarations
across both modules (17 in `QuantumWitnessesAndTransition` and 16 in `PPTThresholdAndKernelBounds`).
Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`,
zero `admit`, zero `native_decide`, zero `unsafe`, and zero warnings.
-/

-- ============================================================================
-- Module 1: QuantumPairMarginals.WitnessesAndTransition (17/17 public theorems)
-- ============================================================================

#check @QuantumPairMarginals.WitnessesAndTransition.capSlack_identity
#print axioms QuantumPairMarginals.WitnessesAndTransition.capSlack_identity
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_cap_and_positivity_bounds
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_cap_and_positivity_bounds
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_proj_cap_quadForm
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_proj_cap_quadForm
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_block0_psd_and_cap_quadForm
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_block0_psd_and_cap_quadForm
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_witness_block11_psd_quadForm
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_witness_block11_psd_quadForm
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_full_3qubit_witness_psd
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_full_3qubit_witness_psd
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_witness_expectation_and_depol
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_witness_expectation_and_depol
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_psd_floor_upper
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_psd_floor_upper
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_psd_floor_attained
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_psd_floor_attained
#check @QuantumPairMarginals.WitnessesAndTransition.qubit_psd_floor_exact_evals
#print axioms QuantumPairMarginals.WitnessesAndTransition.qubit_psd_floor_exact_evals
#check @QuantumPairMarginals.WitnessesAndTransition.centered_coord_norm_sq_le
#print axioms QuantumPairMarginals.WitnessesAndTransition.centered_coord_norm_sq_le
#check @QuantumPairMarginals.WitnessesAndTransition.uniform_witness_block_psd
#print axioms QuantumPairMarginals.WitnessesAndTransition.uniform_witness_block_psd
#check @QuantumPairMarginals.WitnessesAndTransition.uniform_witness_full_3qudit_psd
#print axioms QuantumPairMarginals.WitnessesAndTransition.uniform_witness_full_3qudit_psd
#check @QuantumPairMarginals.WitnessesAndTransition.uniform_witness_excess_and_score
#print axioms QuantumPairMarginals.WitnessesAndTransition.uniform_witness_excess_and_score
#check @QuantumPairMarginals.WitnessesAndTransition.transition_necessity_from_gram
#print axioms QuantumPairMarginals.WitnessesAndTransition.transition_necessity_from_gram
#check @QuantumPairMarginals.WitnessesAndTransition.transition_sufficiency_psd_and_marginals
#print axioms QuantumPairMarginals.WitnessesAndTransition.transition_sufficiency_psd_and_marginals
#check @QuantumPairMarginals.WitnessesAndTransition.transition_exact_ray_evals
#print axioms QuantumPairMarginals.WitnessesAndTransition.transition_exact_ray_evals

-- ============================================================================
-- Module 2: QuantumPairMarginals.PPTAndKernel (16/16 public theorems)
-- ============================================================================

#check @QuantumPairMarginals.PPTAndKernel.ppt_threshold_iff
#print axioms QuantumPairMarginals.PPTAndKernel.ppt_threshold_iff
#check @QuantumPairMarginals.PPTAndKernel.npt_exact_min_eigenvalue_at_d_plus_one
#print axioms QuantumPairMarginals.PPTAndKernel.npt_exact_min_eigenvalue_at_d_plus_one
#check @QuantumPairMarginals.PPTAndKernel.npt_tuned_ray_exact_threshold
#print axioms QuantumPairMarginals.PPTAndKernel.npt_tuned_ray_exact_threshold
#check @QuantumPairMarginals.PPTAndKernel.npt_exact_evals
#print axioms QuantumPairMarginals.PPTAndKernel.npt_exact_evals
#check @QuantumPairMarginals.PPTAndKernel.param_incident_overlap_le_half
#print axioms QuantumPairMarginals.PPTAndKernel.param_incident_overlap_le_half
#check @QuantumPairMarginals.PPTAndKernel.param_rounding_and_realization_bounds
#print axioms QuantumPairMarginals.PPTAndKernel.param_rounding_and_realization_bounds
#check @QuantumPairMarginals.PPTAndKernel.param_marginal_inversion_contraction
#print axioms QuantumPairMarginals.PPTAndKernel.param_marginal_inversion_contraction
#check @QuantumPairMarginals.PPTAndKernel.param_final_correction_lt_one
#print axioms QuantumPairMarginals.PPTAndKernel.param_final_correction_lt_one
#check @QuantumPairMarginals.PPTAndKernel.inclusion_exclusion_identities
#print axioms QuantumPairMarginals.PPTAndKernel.inclusion_exclusion_identities
#check @QuantumPairMarginals.PPTAndKernel.spectral_gap_eigenvalue
#print axioms QuantumPairMarginals.PPTAndKernel.spectral_gap_eigenvalue
#check @QuantumPairMarginals.PPTAndKernel.operator_spectral_gap_domination
#print axioms QuantumPairMarginals.PPTAndKernel.operator_spectral_gap_domination
#check @QuantumPairMarginals.PPTAndKernel.projection_sum_quadratic_gap
#print axioms QuantumPairMarginals.PPTAndKernel.projection_sum_quadratic_gap
#check @QuantumPairMarginals.PPTAndKernel.projection_sum_kernel_domination
#print axioms QuantumPairMarginals.PPTAndKernel.projection_sum_kernel_domination
#check @QuantumPairMarginals.PPTAndKernel.elementary_companion_positivity_iff
#print axioms QuantumPairMarginals.PPTAndKernel.elementary_companion_positivity_iff
#check @QuantumPairMarginals.PPTAndKernel.uniform_Z_upper_bound_iff
#print axioms QuantumPairMarginals.PPTAndKernel.uniform_Z_upper_bound_iff
#check @QuantumPairMarginals.PPTAndKernel.qubit_brauer_spin_concavity_and_threshold
#print axioms QuantumPairMarginals.PPTAndKernel.qubit_brauer_spin_concavity_and_threshold
