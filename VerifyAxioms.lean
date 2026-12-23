-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Wave6Crowns
import Solution

/-!
# `VerifyAxioms.lean` — Exhaustive `#print axioms` Kernel Audit for `Wave6Crowns` (`0TH-2026-098`)

Audits every headline theorem across Pillars 1–5, all non-vacuity / negative controls,
and all 15 `Solution.lean` targets. Every single theorem MUST depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO custom axioms!).
-/

-- Foundation & FpKernelDuality
#print axioms Wave6Crowns.poly4_vanish_at_5
#print axioms Wave6Crowns.quadratic_roots_le_two
#print axioms Wave6Crowns.cauchy_schwarz_fin_int
#print axioms Wave6Crowns.FpKernel.sumVec4_prod_pow
#print axioms Wave6Crowns.FpKernel.fp_kernel_duality

-- Pillar 1 (R317): U^3-Uniform α^8 Variety B_5(p, m)
#print axioms Wave6Crowns.HigherOrderVariety.quarticNorm_mul_exact
#print axioms Wave6Crowns.HigherOrderVariety.quarticNorm_anisotropic
#print axioms Wave6Crowns.HigherOrderVariety.exists_quad_form_rep
#print axioms Wave6Crowns.HigherOrderVariety.quarticNorm_uniform_fibers
#print axioms Wave6Crowns.HigherOrderVariety.hankel_class1_exact
#print axioms Wave6Crowns.HigherOrderVariety.hankel_class2_exact
#print axioms Wave6Crowns.HigherOrderVariety.hankel_class3_bound
#print axioms Wave6Crowns.HigherOrderVariety.hankel_count_upper_bound
#print axioms Wave6Crowns.HigherOrderVariety.permanent_u3_cofactor_exact_all_primes
#print axioms Wave6Crowns.HigherOrderVariety.b5_vandermonde_forces_du_zero_and_cubics
#print axioms Wave6Crowns.HigherOrderVariety.b5_all_5patterns_alpha8_bound
#print axioms Wave6Crowns.HigherOrderVariety.b5_alpha8_asymptotic_regime
#print axioms Wave6Crowns.HigherOrderVariety.b5_direct_product_alpha8_scaling
#print axioms Wave6Crowns.HigherOrderVariety.b5_p5_m1_exact_5ap

-- Pillar 2 (R318): Natural Density-Increment & Simultaneous Fekete-Behrend Barriers
#print axioms Wave6Crowns.NaturalBarrier.dyadicEnvelope_fekete_subadditive
#print axioms Wave6Crowns.NaturalBarrier.dyadicEnvelope_mono_and_one_lip
#print axioms Wave6Crowns.NaturalBarrier.oscProfile_is_dyadicProfile
#print axioms Wave6Crowns.NaturalBarrier.simultaneous_fekete_behrend_oscillation_barrier
#print axioms Wave6Crowns.NaturalBarrier.kelley_meka_vs_behrend_oscillator
#print axioms Wave6Crowns.NaturalBarrier.unamortized_increment_rank_loss_barrier
#print axioms Wave6Crowns.NaturalBarrier.unamortized_strictly_below_behrend
#print axioms Wave6Crowns.NaturalBarrier.behrend_exponent_requires_amortization

-- Pillar 3 (R319): Additive Flag Algebra PSD Engine & Multiplicity Bounds
#print axioms Wave6Crowns.FlagAlgebra.flag_psd_sum_of_squares_nonneg
#print axioms Wave6Crowns.FlagAlgebra.flag_psd_ap3_energy_bound
#print axioms Wave6Crowns.FlagAlgebra.ap3_goodman_monochromatic_exact
#print axioms Wave6Crowns.FlagAlgebra.ap3_goodman_one_color_lb
#print axioms Wave6Crowns.FlagAlgebra.schur_goodman_group_exact
#print axioms Wave6Crowns.FlagAlgebra.schur_interval11_beats_group_goodman
#print axioms Wave6Crowns.FlagAlgebra.flag_m5_low_density_supersat
#print axioms Wave6Crowns.FlagAlgebra.flag_m5_universal_cap_bound
#print axioms Wave6Crowns.FlagAlgebra.flag_m5_mid_density_supersat
#print axioms Wave6Crowns.FlagAlgebra.flag_m8_low_density_supersat
#print axioms Wave6Crowns.FlagAlgebra.flag_m8_universal_cap_bound
#print axioms Wave6Crowns.FlagAlgebra.flag_m8_half_density_supersat
#print axioms Wave6Crowns.FlagAlgebra.flag_m8_high_density_supersat

-- Pillar 4 (R320): Rosa Mixed van der Waerden W(k) & Cameron-Erdős Regularity Bridge
#print axioms Wave6Crowns.RosaCameronErdos.rosa_hitting_iff_rk_bound
#print axioms Wave6Crowns.RosaCameronErdos.rosa_lower_bound_prime
#print axioms Wave6Crowns.RosaCameronErdos.rosa_cumulative_drift_cost
#print axioms Wave6Crowns.RosaCameronErdos.rosa_upper_bound_all_k
#print axioms Wave6Crowns.RosaCameronErdos.rosa_exact_all_primes
#print axioms Wave6Crowns.RosaCameronErdos.rosa_lower_bound_prime_plus_one
#print axioms Wave6Crowns.RosaCameronErdos.rosa_exact_k4
#print axioms Wave6Crowns.RosaCameronErdos.rosa_exact_k6
#print axioms Wave6Crowns.RosaCameronErdos.rosa_exact_table
#print axioms Wave6Crowns.RosaCameronErdos.rosa_residue_class_floor
#print axioms Wave6Crowns.RosaCameronErdos.cameron_erdos_hereditary_lower_bound
#print axioms Wave6Crowns.RosaCameronErdos.cameron_erdos_submultiplicative
#print axioms Wave6Crowns.RosaCameronErdos.cameron_erdos_dyadic_regularity_bridge
#print axioms Wave6Crowns.RosaCameronErdos.cameron_erdos_k3_exact_table

-- Pillar 5 (R321): Korsky Harmonic Duality, Yao Zhi Energy/BSG & Cushman-Glidewell Rudin
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_divisor_reciprocal_duality
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_parametric_family
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_complete_parametrization
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_near_one_infinite_family
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_no_three_powers_of_two
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_no_three_primes
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_quantitative_r3_transfer
#print axioms Wave6Crowns.KorskyZhiRudin.korsky_exact_hharm_table
#print axioms Wave6Crowns.KorskyZhiRudin.zhi_energy_log_convex
#print axioms Wave6Crowns.KorskyZhiRudin.zhi_holder_cleared_energy_interpolation
#print axioms Wave6Crowns.KorskyZhiRudin.zhi_popular_sum_sifting
#print axioms Wave6Crowns.KorskyZhiRudin.persistent_bsg_hereditary_core
#print axioms Wave6Crowns.KorskyZhiRudin.persistent_bsg_z17_witness
#print axioms Wave6Crowns.KorskyZhiRudin.rudin_three_squares_24_dvd_diff
#print axioms Wave6Crowns.KorskyZhiRudin.rudin_square_energy_factorization
#print axioms Wave6Crowns.KorskyZhiRudin.rudin_sqrt_8_over_3_lower_bound
#print axioms Wave6Crowns.KorskyZhiRudin.rudin_finite_witnesses

-- Non-Vacuity & Negative Controls
#print axioms Wave6Crowns.Controls.control1_quarticNorm_isotropic_mod3
#print axioms Wave6Crowns.Controls.control2_b5_p5_m7_nonvacuous
#print axioms Wave6Crowns.Controls.control3_increment_schema_contrast
#print axioms Wave6Crowns.Controls.control4_flag_m5_cap_exact_sharpness
#print axioms Wave6Crowns.Controls.control5_rosa_composite_strict_gap
#print axioms Wave6Crowns.Controls.control6_rosa_drift_witness_k4
#print axioms Wave6Crowns.Controls.control7_korsky_witness_vs_pow2
#print axioms Wave6Crowns.Controls.control8_zhi_strict_and_rudin_min

-- All 15 Challenge/Solution Targets
#print axioms Wave6Solution.proof_01_fp_kernel_duality
#print axioms Wave6Solution.proof_02_b5_all_5patterns_alpha8
#print axioms Wave6Solution.proof_03_b5_p5_m1_exact
#print axioms Wave6Solution.proof_04_kelley_meka_vs_behrend_oscillator
#print axioms Wave6Solution.proof_05_behrend_requires_amortization
#print axioms Wave6Solution.proof_06_flag_m5_low_supersat
#print axioms Wave6Solution.proof_07_flag_m8_low_and_high
#print axioms Wave6Solution.proof_08_rosa_exact_all_primes
#print axioms Wave6Solution.proof_09_rosa_prime_plus_one_and_composites
#print axioms Wave6Solution.proof_10_rosa_cumulative_drift_cost
#print axioms Wave6Solution.proof_11_cameron_erdos_regularity_bridge
#print axioms Wave6Solution.proof_12_korsky_duality_and_prohibitions
#print axioms Wave6Solution.proof_13_korsky_exact_hharm
#print axioms Wave6Solution.proof_14_zhi_holder_and_persistent_bsg
#print axioms Wave6Solution.proof_15_rudin_24_and_sqrt_8_over_3
