-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Wave6Crowns

/-!
# `Challenge.lean` — Standalone Specification Targets for Wave-6 Sovereign Suite (`0TH-2026-098`)

Defines 15 canonical target propositions spanning all five Wave-6 pillars (`R317–R321`),
independently discharged with zero `sorry` and zero custom axioms in `Solution.lean`.
-/

namespace Wave6Challenge

open Wave6Crowns
open Wave6Crowns.FpKernel
open Wave6Crowns.HigherOrderVariety
open Wave6Crowns.NaturalBarrier
open Wave6Crowns.FlagAlgebra
open Wave6Crowns.RosaCameronErdos
open Wave6Crowns.KorskyZhiRudin

def target_01_fp_kernel_duality : Prop :=
  ∀ {p k n : Nat}, IsPrimeNat p → ∀ (M : Fin k → Fin n → Fin p),
    p ^ k * countKer p M = p ^ n * countLeftKer p M

def target_02_b5_all_5patterns_alpha8 : Prop :=
  ∀ {p m : Nat}, IsPrimeNat p → p % 2 = 1 →
    ∀ {i_rt r s0 s1 s2 s3 s4 : Int},
      (p : Int) ∣ (i_rt * i_rt + 1) →
      (∀ t : Int, ¬ ((p : Int) ∣ (t * t - r))) →
      ¬ ((p : Int) ∣ (s1 - s0)) → ¬ ((p : Int) ∣ (s2 - s0)) →
      ¬ ((p : Int) ∣ (s3 - s0)) → ¬ ((p : Int) ∣ (s4 - s0)) →
      ¬ ((p : Int) ∣ (s2 - s1)) → ¬ ((p : Int) ∣ (s3 - s1)) →
      ¬ ((p : Int) ∣ (s4 - s1)) → ¬ ((p : Int) ∣ (s3 - s2)) →
      ¬ ((p : Int) ∣ (s4 - s2)) → ¬ ((p : Int) ∣ (s4 - s3)) →
      (p ^ 3 - 1) * (2 * p - 1) ^ m ≤ p ^ (2 * m) →
      p ^ 8 * countPattern5_B5 p m r s0 s1 s2 s3 s4 ≤ 4 * (p ^ (3 * m + 4)) ^ 2

def target_03_b5_p5_m1_exact : Prop :=
  cardB5_p5_m1_fast = 10045 ∧ count5AP_B5_p5_m1_fast = 11785 ∧
  count5AP_B5_p5_m1_fast < 5 ^ 6 ∧ 165 * count5AP_B5_p5_m1_fast < 5 ^ 9 ∧
  countPermCofactorsZero 5 = 489

def target_04_kelley_meka_vs_behrend_oscillator : Prop :=
  ∃ f : Nat → Nat,
    (∀ M N, f (M + N) ≤ f M + f N) ∧
    (∀ N, f N ≤ f (N + 1) ∧ f (N + 1) ≤ f N + 1) ∧
    (∀ M N, 1 ≤ M → 1 ≤ N → f M * f N ≤ f (16 * M * N)) ∧
    (∀ j : Nat,
      let Lp := (oscHeight 12 (j + 1)) ^ 2
      let Lt := (oscHeight 12 j) ^ 12
      (f (2 ^ Lp) * 2 ^ (oscProfile 12 Lp) = 2 ^ Lp ∧ Lp ≤ (oscProfile 12 Lp) ^ 2) ∧
      (f (2 ^ Lt) * 2 ^ (oscProfile 12 Lt) = 2 ^ Lt ∧ (oscProfile 12 Lt) ^ 12 ≤ 2 ^ 12 * Lt))

def target_05_behrend_requires_amortization : Prop :=
  ∀ (S : UnamortizedIncrementSchema) {C : Nat}, 1 ≤ C →
    (∀ D : Nat, 1 ≤ D → S.c1 * S.c2 * D ^ (S.a + S.b) ≤ C * (D * D)) →
    S.a + S.b ≤ 2

def target_06_flag_m5_low_supersat : Prop :=
  ∀ {N : Nat} (G : FinAbGroup N), G.ScalarInv 2 → G.ScalarInv 3 →
    ∀ (A : Fin N → Bool),
      (cardBool A : Int) * (8 * (cardBool A : Int) - 3 * (N : Int) - 5) ≤ 8 * (nontrivialAP3 G A : Int)

def target_07_flag_m8_low_and_high : Prop :=
  ∀ {N : Nat} (G : FinAbGroup N), G.ScalarInv 2 → G.ScalarInv 3 → G.ScalarInv 5 → G.ScalarInv 7 →
    ∀ (A : Fin N → Bool),
      (cardBool A : Int) * (239 * (cardBool A : Int) - 84 * (N : Int) - 155) ≤ 312 * (nontrivialAP3 G A : Int) ∧
      (cardBool A : Int) * (277 * (cardBool A : Int) - 126 * (N : Int) - 151) ≤ 156 * (nontrivialAP3 G A : Int)

def target_08_rosa_exact_all_primes : Prop :=
  ∀ {p : Nat}, IsPrimeNat p → IsRosaThreshold p (p * (p - 1) + 1)

def target_09_rosa_prime_plus_one_and_composites : Prop :=
  (∀ {p : Nat}, IsPrimeNat p → 3 ≤ p → ∃ H : List Nat, H.length = p ∧ IsHittingSet (p + 1) (p * p + 2) H) ∧
  IsRosaThreshold 4 12 ∧ IsRosaThreshold 6 28

def target_10_rosa_cumulative_drift_cost : Prop :=
  ∀ {p g m : Nat} {H : List Nat}, 2 ≤ p → 1 ≤ m → H.length ≤ (p + g) - 1 →
    IsHittingSet (p + g) (((p + g) - 1) * p + m) H →
    m ≤ 2 * posDrift p (canonicalHoles (((p + g) - 1) * p + m) H) + 2 * g

def target_11_cameron_erdos_regularity_bridge : Prop :=
  ∀ {k N r Δ t : Nat}, 2 ≤ k → countKAPFree k N ≤ 2 ^ (r + Δ) →
    ∀ (A : Fin (t * N) → Bool), IsKAPFree k (t * N) A → countTrue A ≤ t * (r + Δ)

def target_12_korsky_duality_and_prohibitions : Prop :=
  (∀ {D a b c : Nat}, 0 < D → 0 < a → a < b → b < c → a ∣ D → b ∣ D → c ∣ D →
    (IsHarmonicTriple a b c ↔ Is3AP (D / c) (D / b) (D / a))) ∧
  (∀ x y z : Nat, ¬ IsHarmonicTriple (2 ^ x) (2 ^ y) (2 ^ z)) ∧
  (∀ {p q r : Nat}, IsPrimeNat p → IsPrimeNat q → IsPrimeNat r → ¬ IsHarmonicTriple p q r)

def target_13_korsky_exact_hharm : Prop :=
  IsExactHHarm 5 5 ∧ IsExactHHarm 6 5 ∧ IsExactHHarm 10 9 ∧
  IsExactHHarm 12 11 ∧ IsExactHHarm 15 13 ∧ IsExactHHarm 18 15

def target_14_zhi_holder_and_persistent_bsg : Prop :=
  (∀ {N : Nat} (r : Fin N → Nat) (a u v : Nat),
    (energyMoment (a + u) r) ^ (u + v) ≤ (energyMoment a r) ^ v * (energyMoment (a + u + v) r) ^ u) ∧
  (∀ {N K m : Nat} (G : FinAbGroup N) (A' B : Fin N → Bool),
    (∀ x, B x = true → A' x = true) → cardSumset G A' ≤ K * cardBool A' → cardBool A' ≤ m * cardBool B →
    cardSumset G B ≤ m * K * cardBool B ∧ cardBool B ^ 4 ≤ K * cardBool A' * addEnergy G B)

def target_15_rudin_24_and_sqrt_8_over_3 : Prop :=
  (∀ {x y z : Nat}, Nat.gcd x y = 1 → x < y → x * x + z * z = 2 * (y * y) → 24 ∣ (y * y - x * x)) ∧
  (∀ M : Nat, 1 ≤ M →
    let L := M * (3 * M - 1) / 2 + 1
    (∃ f : Fin (2 * M) → Fin L,
      (∀ u v, f u = f v → u = v) ∧ (∀ u, IsSquareNat (1 + 24 * (f u).val))) ∧
    8 * (L - 1) ≤ 3 * (2 * M) ^ 2)

end Wave6Challenge
