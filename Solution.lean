-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Challenge

/-!
# `Solution.lean` — Zero-`sorry` Proofs of All 15 `Challenge.lean` Targets (`0TH-2026-098`)
-/

namespace Wave6Solution

open Wave6Crowns
open Wave6Crowns.FpKernel
open Wave6Crowns.HigherOrderVariety
open Wave6Crowns.NaturalBarrier
open Wave6Crowns.FlagAlgebra
open Wave6Crowns.RosaCameronErdos
open Wave6Crowns.KorskyZhiRudin
open Wave6Challenge

theorem proof_01_fp_kernel_duality : target_01_fp_kernel_duality :=
  fun {_p k n} hp M => fp_kernel_duality hp k n M

theorem proof_02_b5_all_5patterns_alpha8 : target_02_b5_all_5patterns_alpha8 :=
  fun {_p _m} hp hodd {_i_rt _r _s0 _s1 _s2 _s3 _s4} hi hr h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hm =>
    b5_alpha8_asymptotic_regime hp hodd hi hr h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hm

theorem proof_03_b5_p5_m1_exact : target_03_b5_p5_m1_exact :=
  b5_p5_m1_exact_5ap

theorem proof_04_kelley_meka_vs_behrend_oscillator : target_04_kelley_meka_vs_behrend_oscillator :=
  kelley_meka_vs_behrend_oscillator

theorem proof_05_behrend_requires_amortization : target_05_behrend_requires_amortization :=
  fun S {_C} hC hreach => behrend_exponent_requires_amortization S hC hreach

theorem proof_06_flag_m5_low_supersat : target_06_flag_m5_low_supersat :=
  fun G h2 h3 A => flag_m5_low_density_supersat G h2 h3 A

theorem proof_07_flag_m8_low_and_high : target_07_flag_m8_low_and_high :=
  fun G h2 h3 h5 h7 A =>
    ⟨flag_m8_low_density_supersat G h2 h3 h5 h7 A, flag_m8_high_density_supersat G h2 h3 h5 h7 A⟩

theorem proof_08_rosa_exact_all_primes : target_08_rosa_exact_all_primes :=
  fun hp => rosa_exact_all_primes hp

theorem proof_09_rosa_prime_plus_one_and_composites : target_09_rosa_prime_plus_one_and_composites :=
  ⟨fun hp hp3 => rosa_lower_bound_prime_plus_one hp hp3, rosa_exact_k4, rosa_exact_k6⟩

theorem proof_10_rosa_cumulative_drift_cost : target_10_rosa_cumulative_drift_cost :=
  fun hp hm1 hlen hH => rosa_cumulative_drift_cost hp hm1 hlen hH

theorem proof_11_cameron_erdos_regularity_bridge : target_11_cameron_erdos_regularity_bridge :=
  fun hk hCE A hA => cameron_erdos_dyadic_regularity_bridge hk hCE A hA

theorem proof_12_korsky_duality_and_prohibitions : target_12_korsky_duality_and_prohibitions :=
  ⟨fun hD ha0 hab hbc hda hdb hdc => korsky_divisor_reciprocal_duality hD ha0 hab hbc hda hdb hdc,
   korsky_no_three_powers_of_two,
   fun hp hq hr => korsky_no_three_primes hp hq hr⟩

theorem proof_13_korsky_exact_hharm : target_13_korsky_exact_hharm :=
  korsky_exact_hharm_table

theorem proof_14_zhi_holder_and_persistent_bsg : target_14_zhi_holder_and_persistent_bsg :=
  ⟨fun r a u v => zhi_holder_cleared_energy_interpolation r (u + v) a u v rfl,
   fun G A' B hsub hdbl hdense =>
     let h := persistent_bsg_hereditary_core G A' B hsub hdbl hdense
     ⟨h.1, h.2.1⟩⟩

theorem proof_15_rudin_24_and_sqrt_8_over_3 : target_15_rudin_24_and_sqrt_8_over_3 :=
  ⟨fun hcop hxy hap => rudin_three_squares_24_dvd_diff hcop hxy hap,
   rudin_sqrt_8_over_3_lower_bound⟩

end Wave6Solution
