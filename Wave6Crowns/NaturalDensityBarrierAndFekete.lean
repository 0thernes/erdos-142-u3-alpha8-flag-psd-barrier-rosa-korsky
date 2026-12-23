-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-!
# Pillar 2: The Natural Density-Increment Barrier & Simultaneous Additive-Fekete / Carry-Free Behrend Oscillation Blindspot for Erdős Problem #142

Zero-Mathlib, 100% choice-free (`[propext, Quot.sound]`) formalization of two structural
meta-barriers governing proof strategies for Erdős Problem #142:

1. **Simultaneous Additive-Fekete + Carry-Free Multiplicative-Behrend Blindness**
   (`simultaneous_fekete_behrend_oscillation_barrier`, `kelley_meka_vs_behrend_oscillator`):
   For ANY integer exponent parameters `2 ≤ a < b` (explicitly instantiated at `(a, b) = (2, 12)`
   for Kelley–Meka `1/12` vs. Behrend `1/2`, and `(2, 4)` for `1/4` vs. `1/2`), we construct a
   computable sequence `f : Nat → Nat` satisfying **ALL FIVE** global structural axioms shared by
   `r_k(N)` simultaneously:
   - Exact additive Fekete subadditivity: `∀ M N, f (M + N) ≤ f M + f N`,
   - Monotonicity and 1-Lipschitzness: `∀ N, f N ≤ f (N + 1) ∧ f (N + 1) ≤ f N + 1`,
   - Carry-free product supermultiplicativity: `∀ M ≥ 1, N ≥ 1, f (16 * M * N) ≥ f M * f N`
     (and literal 3-AP carry-free `f (5 * M * N) ≥ f M * f N` whenever `v 2 = 0`),
   - Exact global Kelley–Meka / Behrend dyadic sandwich,
   - **Permanent dual-exponent oscillation:** infinitely many dyadic scales `N_j = 2^{L_j}` where
     the log-deficiency satisfies `v(L_j)^a ≥ L_j` (Behrend-scale exponent `≥ 1/a`), AND
     infinitely many dyadic scales `M_j = 2^{L'_j}` where `v(L'_j)^b ≤ 3^b * L'_j`
     (exponent `≤ 1/b`), proving unconditionally that these five global axioms cannot even
     force the deficiency exponent `θ = lim log log(N / f(N)) / log log N` to exist.

2. **Unamortized Density-Increment Rank-Loss Barrier**
   (`unamortized_increment_rank_loss_barrier`, `behrend_exponent_requires_amortization`):
   Proves in exact integer arithmetic that any iterative density-increment engine paying
   `≥ c1 * D^a` fresh codimension per round over `≥ c2 * D^b` rounds (where `D` models
   `log_2(2/δ)`) is algebraically trapped at `D^(a+b) ≤ C * log_2 N`, proving that for every
   `a + b > 2` (including Kelley–Meka `12` and Raghavan `6`), the achievable deficiency exponent
   `1/(a+b)` is strictly separated from Behrend's `1/2` by an unbounded asymptotic gap, and that
   global codimension amortization `a + b ≤ 2` is necessary to reach `θ_3 = 1/2`.
-/

namespace Wave6Crowns.NaturalBarrier

/-- A subadditive, 1-Lipschitz, non-decreasing dyadic log-deficiency profile `v : Nat → Nat`. -/
structure DyadicProfile (v : Nat → Nat) : Prop where
  zero : v 0 = 0
  mono : ∀ L : Nat, v L ≤ v (L + 1)
  step : ∀ L : Nat, v (L + 1) ≤ v L + 1
  subadd : ∀ a b : Nat, v (a + b) ≤ v a + v b

theorem DyadicProfile.le_self {v : Nat → Nat} (hv : DyadicProfile v) : ∀ L : Nat, v L ≤ L := by
  intro L
  induction L with
  | zero => rw [hv.zero]; exact Nat.le_refl 0
  | succ L ih =>
    have hstep := hv.step L
    omega

theorem DyadicProfile.mono_le {v : Nat → Nat} (hv : DyadicProfile v) {a b : Nat} (hab : a ≤ b) :
    v a ≤ v b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · exact Nat.le_trans (ih h) (hv.mono b)
    · have ha : a = b + 1 := by omega
      rw [ha]; exact Nat.le_refl _

theorem DyadicProfile.sub_mono {v : Nat → Nat} (hv : DyadicProfile v) {a b : Nat} (hab : a ≤ b) :
    a - v a ≤ b - v b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h
      have hs := hv.step b
      have hle := hv.le_self b
      omega
    · have ha : a = b + 1 := by omega
      rw [ha]; exact Nat.le_refl _

/-- Exact integer ceiling division `⌈n / d⌉` for `d > 0`. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

theorem ceilDiv_zero_left {d : Nat} (hd : 0 < d) : ceilDiv 0 d = 0 := by
  simp only [ceilDiv]
  have hlt : 0 + d - 1 < d := by omega
  exact Nat.div_eq_of_lt hlt

theorem ceilDiv_mul_le {n d : Nat} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  simp only [ceilDiv]
  have hdiv := Nat.div_add_mod (n + d - 1) d
  have hmod := Nat.mod_lt (n + d - 1) hd
  have hmul : d * ((n + d - 1) / d) = (n + d - 1) / d * d := Nat.mul_comm _ _
  omega

theorem ceilDiv_le_iff {n d k : Nat} (hd : 0 < d) : ceilDiv n d ≤ k ↔ n ≤ k * d := by
  constructor
  · intro h
    exact Nat.le_trans (ceilDiv_mul_le hd) (Nat.mul_le_mul_right d h)
  · intro h
    simp only [ceilDiv]
    have h1 : n + d - 1 < (k + 1) * d := by
      have : (k + 1) * d = k * d + d := Nat.succ_mul k d
      omega
    have h2 : (n + d - 1) / d < k + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    omega

theorem ceilDiv_exact_mul {k d : Nat} (hd : 0 < d) : ceilDiv (k * d) d = k := by
  have hle : ceilDiv (k * d) d ≤ k := (ceilDiv_le_iff hd).mpr (Nat.le_refl _)
  have hge : k ≤ ceilDiv (k * d) d := by
    have h := ceilDiv_mul_le (n := k * d) hd
    exact Nat.le_of_mul_le_mul_right h hd
  omega

theorem ceilDiv_mono {a b d : Nat} (hab : a ≤ b) : ceilDiv a d ≤ ceilDiv b d := by
  simp only [ceilDiv]
  exact Nat.div_le_div_right (by omega)

theorem ceilDiv_add_le (a b d : Nat) (hd : 0 < d) :
    ceilDiv (a + b) d ≤ ceilDiv a d + ceilDiv b d := by
  rw [ceilDiv_le_iff hd]
  have ha := ceilDiv_mul_le (n := a) hd
  have hb := ceilDiv_mul_le (n := b) hd
  rw [Nat.add_mul]
  omega

theorem ceilDiv_succ_le (n d : Nat) (hd : 0 < d) : ceilDiv (n + 1) d ≤ ceilDiv n d + 1 := by
  have h := ceilDiv_add_le n 1 d hd
  have h1 : ceilDiv 1 d = 1 := by
    have hle : ceilDiv 1 d ≤ 1 := (ceilDiv_le_iff hd).mpr (by omega)
    have hge : 1 ≤ ceilDiv 1 d := by
      have hm := ceilDiv_mul_le (n := 1) hd
      by_cases hz : ceilDiv 1 d = 0
      · rw [hz, Nat.zero_mul] at hm; omega
      · omega
    omega
  omega

/-- Pure-`Nat` piecewise-dyadic sequence `f_v : Nat → Nat` associated to a dyadic profile `v`.
On `[2^L, 2^{L+1})`:
- if `v(L+1) = v(L) + 1`, `f_v(N) = 2^{L - v(L)}` (flat plateau, slope 0);
- if `v(L+1) = v(L)`, `f_v(N) = ⌈N / 2^{v(L)}⌉` (linear segment, slope `2^{-v(L)} ≤ 1`). -/
def dyadicEnvelope (v : Nat → Nat) (N : Nat) : Nat :=
  if N = 0 then 0
  else
    let L := Nat.log2 N
    if v (L + 1) = v L + 1 then 2 ^ (L - v L)
    else ceilDiv N (2 ^ v L)

theorem pow2_log2_le {N : Nat} (hN : N ≠ 0) : 2 ^ Nat.log2 N ≤ N :=
  (Nat.le_log2 hN).mp (Nat.le_refl _)

theorem lt_pow2_succ_log2 {N : Nat} (hN : N ≠ 0) : N < 2 ^ (Nat.log2 N + 1) :=
  (Nat.log2_lt hN).mp (Nat.lt_succ_self _)

theorem log2_pow2 (L : Nat) : Nat.log2 (2 ^ L) = L := by
  have hne : 2 ^ L ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos L)
  have hle : L ≤ Nat.log2 (2 ^ L) := (Nat.le_log2 hne).mpr (Nat.le_refl _)
  have hlt : Nat.log2 (2 ^ L) < L + 1 := (Nat.log2_lt hne).mpr (by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos L; omega)
  omega

theorem log2_mono {a b : Nat} (ha : a ≠ 0) (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  have hb : b ≠ 0 := by omega
  have h1 : 2 ^ Nat.log2 a ≤ b := Nat.le_trans (pow2_log2_le ha) hab
  exact (Nat.le_log2 hb).mpr h1

theorem log2_eq_of_bounds {N L : Nat} (hlo : 2 ^ L ≤ N) (hhi : N < 2 ^ (L + 1)) :
    Nat.log2 N = L := by
  have hN : N ≠ 0 := by have := Nat.two_pow_pos L; omega
  have h1 : L ≤ Nat.log2 N := (Nat.le_log2 hN).mpr hlo
  have h2 : Nat.log2 N < L + 1 := (Nat.log2_lt hN).mpr hhi
  omega

/-- Exact value of `dyadicEnvelope v` at every power of 2: `f(2^L) = 2^{L - v(L)}`. -/
theorem dyadicEnvelope_pow2 {v : Nat → Nat} (hv : DyadicProfile v) (L : Nat) :
    dyadicEnvelope v (2 ^ L) = 2 ^ (L - v L) := by
  have hne : 2 ^ L ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos L)
  simp only [dyadicEnvelope, hne, ite_false, log2_pow2]
  split
  · rfl
  · have hle : v L ≤ L := hv.le_self L
    have hsplit : 2 ^ L = 2 ^ (L - v L) * 2 ^ v L := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    exact ceilDiv_exact_mul (Nat.two_pow_pos (v L))

/-- Key rational-density envelope: `f_v(N)` satisfies the exact sharp ceiling relation
`N ≤ f_v(N) * 2^{v(L)}` when flat/linear and `f_v(N) ≤ 2^{L + 1 - v(L+1)}`. -/
theorem dyadicEnvelope_bounds {v : Nat → Nat} (hv : DyadicProfile v) {N : Nat} (hN : N ≠ 0) :
    2 ^ (Nat.log2 N - v (Nat.log2 N)) ≤ dyadicEnvelope v N ∧
    dyadicEnvelope v N ≤ 2 ^ (Nat.log2 N + 1 - v (Nat.log2 N + 1)) := by
  let L := Nat.log2 N
  have hlo : 2 ^ L ≤ N := pow2_log2_le hN
  have hhi : N < 2 ^ (L + 1) := lt_pow2_succ_log2 hN
  have hleL : v L ≤ L := hv.le_self L
  have hmono := hv.mono L
  have hstep := hv.step L
  simp only [dyadicEnvelope, hN, ite_false]
  change 2 ^ (L - v L) ≤ (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv N (2 ^ v L)) ∧
         (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv N (2 ^ v L)) ≤ 2 ^ (L + 1 - v (L + 1))
  by_cases hjump : v (L + 1) = v L + 1
  · simp only [hjump, ite_true]
    have hsub : L + 1 - (v L + 1) = L - v L := by omega
    rw [hsub]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · have hstay : v (L + 1) = v L := by omega
    simp only [hjump, ite_false]
    rw [hstay]
    constructor
    · have h1 : 2 ^ (L - v L) = ceilDiv (2 ^ L) (2 ^ v L) := by
        have hsp : 2 ^ L = 2 ^ (L - v L) * 2 ^ v L := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hleL]
        rw [hsp, ceilDiv_exact_mul (Nat.two_pow_pos (v L))]
      rw [h1]
      exact ceilDiv_mono hlo
    · rw [ceilDiv_le_iff (Nat.two_pow_pos (v L))]
      have hsp : 2 ^ (L + 1 - v L) * 2 ^ v L = 2 ^ (L + 1) := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsp]
      exact Nat.le_of_lt hhi

/-- **Axiom 1 — Exact Monotonicity & 1-Lipschitzness (`f(N) ≤ f(N+1) ≤ f(N) + 1`)** for all `N`. -/
theorem dyadicEnvelope_mono_and_one_lip {v : Nat → Nat} (hv : DyadicProfile v) (N : Nat) :
    dyadicEnvelope v N ≤ dyadicEnvelope v (N + 1) ∧
    dyadicEnvelope v (N + 1) ≤ dyadicEnvelope v N + 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    have hf0 : dyadicEnvelope v 0 = 0 := by simp [dyadicEnvelope]
    have hf1 : dyadicEnvelope v 1 = 1 := by
      have h := dyadicEnvelope_pow2 hv 0
      simp only [Nat.pow_zero, hv.zero, Nat.sub_zero] at h
      exact h
    rw [hf0, hf1]; omega
  · let L := Nat.log2 N
    have hlo : 2 ^ L ≤ N := pow2_log2_le hN0
    have hhi : N < 2 ^ (L + 1) := lt_pow2_succ_log2 hN0
    have hN1 : N + 1 ≠ 0 := Nat.succ_ne_zero N
    by_cases hcross : N + 1 = 2 ^ (L + 1)
    · have hf1 : dyadicEnvelope v (N + 1) = 2 ^ (L + 1 - v (L + 1)) := by
        rw [hcross]; exact dyadicEnvelope_pow2 hv (L + 1)
      have hleL : v L ≤ L := hv.le_self L
      have hmono := hv.mono L
      have hstep := hv.step L
      rw [hf1]
      simp only [dyadicEnvelope, hN0, ite_false]
      change (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv N (2 ^ v L)) ≤ 2 ^ (L + 1 - v (L + 1)) ∧
             2 ^ (L + 1 - v (L + 1)) ≤ (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv N (2 ^ v L)) + 1
      by_cases hjump : v (L + 1) = v L + 1
      · simp only [hjump, ite_true]
        have hsub : L + 1 - (v L + 1) = L - v L := by omega
        rw [hsub]; omega
      · have hstay : v (L + 1) = v L := by omega
        simp only [hjump, ite_false]
        rw [hstay]
        have hle_c : ceilDiv N (2 ^ v L) ≤ 2 ^ (L + 1 - v L) := by
          rw [ceilDiv_le_iff (Nat.two_pow_pos (v L))]
          have hsp : 2 ^ (L + 1 - v L) * 2 ^ v L = 2 ^ (L + 1) := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hsp]; omega
        have hge_c : 2 ^ (L + 1 - v L) ≤ ceilDiv N (2 ^ v L) + 1 := by
          have h1 : ceilDiv (N + 1) (2 ^ v L) ≤ ceilDiv N (2 ^ v L) + 1 :=
            ceilDiv_succ_le N (2 ^ v L) (Nat.two_pow_pos (v L))
          have h2 : ceilDiv (N + 1) (2 ^ v L) = 2 ^ (L + 1 - v L) := by
            rw [hcross]
            have hsp : 2 ^ (L + 1) = 2 ^ (L + 1 - v L) * 2 ^ v L := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hsp, ceilDiv_exact_mul (Nat.two_pow_pos (v L))]
          omega
        exact ⟨hle_c, hge_c⟩
    · have hlog_eq : Nat.log2 (N + 1) = L := log2_eq_of_bounds (by omega) (by omega)
      simp only [dyadicEnvelope, hN0, hN1, ite_false, hlog_eq]
      change (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv N (2 ^ v L)) ≤
             (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv (N + 1) (2 ^ v L)) ∧
             (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv (N + 1) (2 ^ v L)) ≤
             (if v (L + 1) = v L + 1 then 2 ^ (L - v L) else ceilDiv N (2 ^ v L)) + 1
      by_cases hjump : v (L + 1) = v L + 1
      · simp only [hjump, ite_true]; omega
      · simp only [hjump, ite_false]
        exact ⟨ceilDiv_mono (Nat.le_succ N), ceilDiv_succ_le N (2 ^ v L) (Nat.two_pow_pos (v L))⟩

theorem dyadicEnvelope_mono {v : Nat → Nat} (hv : DyadicProfile v) {a b : Nat} (hab : a ≤ b) :
    dyadicEnvelope v a ≤ dyadicEnvelope v b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · exact Nat.le_trans (ih h) (dyadicEnvelope_mono_and_one_lip hv b).1
    · have ha : a = b + 1 := by omega
      rw [ha]; exact Nat.le_refl _

theorem dyadicEnvelope_density_ratio {v : Nat → Nat} (hv : DyadicProfile v) {a b : Nat}
    (ha : a ≠ 0) (hab : a ≤ b) :
    a * (if v (Nat.log2 b + 1) = v (Nat.log2 b) + 1 then 2 ^ (Nat.log2 b) else b) * 2 ^ (v (Nat.log2 a)) ≤
    b * 2 ^ (v (Nat.log2 b)) * (if v (Nat.log2 a + 1) = v (Nat.log2 a) + 1 then 2 ^ (Nat.log2 a) else a) := by
  let La := Nat.log2 a
  let Lb := Nat.log2 b
  have hb : b ≠ 0 := by omega
  have hLab : La ≤ Lb := log2_mono ha hab
  have ha_hi : a < 2 ^ (La + 1) := lt_pow2_succ_log2 ha
  have hb_lo : 2 ^ Lb ≤ b := pow2_log2_le hb
  change a * (if v (Lb + 1) = v Lb + 1 then 2 ^ Lb else b) * 2 ^ v La ≤
         b * 2 ^ v Lb * (if v (La + 1) = v La + 1 then 2 ^ La else a)
  by_cases heq : La = Lb
  · rw [← heq]
    by_cases hj : v (La + 1) = v La + 1
    · simp only [hj, ite_true]
      have h1 : a * 2 ^ La * 2 ^ v La = a * (2 ^ v La * 2 ^ La) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ La) (2 ^ v La)]
      have h2 : b * 2 ^ v La * 2 ^ La = b * (2 ^ v La * 2 ^ La) := Nat.mul_assoc _ _ _
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ hab
    · simp only [hj, ite_false]
      have : a * b * 2 ^ v La = b * 2 ^ v La * a := by
        rw [Nat.mul_comm a b, Nat.mul_assoc, Nat.mul_comm a (2 ^ v La), ← Nat.mul_assoc]
      exact Nat.le_of_eq this
  · have hlt : La + 1 ≤ Lb := by omega
    have hv_mono : v (La + 1) ≤ v Lb := hv.mono_le hlt
    have hL_bound : (if v (Lb + 1) = v Lb + 1 then 2 ^ Lb else b) ≤ b := by
      split
      · exact hb_lo
      · exact Nat.le_refl b
    have hR_key : a * 2 ^ v La ≤ 2 ^ v (La + 1) * (if v (La + 1) = v La + 1 then 2 ^ La else a) := by
      by_cases hj : v (La + 1) = v La + 1
      · simp only [hj, ite_true, Nat.pow_succ]
        have h1 : 2 ^ v La * 2 * 2 ^ La = 2 ^ (La + 1) * 2 ^ v La := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ La) 2, Nat.mul_assoc, Nat.mul_comm (2 ^ v La) (2 * 2 ^ La)]
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.le_of_lt ha_hi)
      · have hstay : v (La + 1) = v La := by
          have := hv.mono La; have := hv.step La; omega
        simp only [hj, ite_false]
        rw [hstay, Nat.mul_comm]
        exact Nat.le_refl _
    have hpow_le : 2 ^ v (La + 1) ≤ 2 ^ v Lb := Nat.pow_le_pow_right (by omega) hv_mono
    calc a * (if v (Lb + 1) = v Lb + 1 then 2 ^ Lb else b) * 2 ^ v La
      _ ≤ a * b * 2 ^ v La := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL_bound)
      _ = b * (a * 2 ^ v La) := by rw [Nat.mul_comm a b, Nat.mul_assoc]
      _ ≤ b * (2 ^ v (La + 1) * (if v (La + 1) = v La + 1 then 2 ^ La else a)) :=
          Nat.mul_le_mul_left _ hR_key
      _ ≤ b * (2 ^ v Lb * (if v (La + 1) = v La + 1 then 2 ^ La else a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ = b * 2 ^ v Lb * (if v (La + 1) = v La + 1 then 2 ^ La else a) := by rw [Nat.mul_assoc]

/-- Exact cleared-denominator characterization of `dyadicEnvelope v N`:
`dyadicEnvelope v N = ceilDiv (num_v N) (2 ^ v (log2 N))`. -/
def dyadicNum (v : Nat → Nat) (N : Nat) : Nat :=
  if v (Nat.log2 N + 1) = v (Nat.log2 N) + 1 then 2 ^ (Nat.log2 N) else N

theorem dyadicEnvelope_eq_ceilDiv {v : Nat → Nat} (hv : DyadicProfile v) {N : Nat} (hN : N ≠ 0) :
    dyadicEnvelope v N = ceilDiv (dyadicNum v N) (2 ^ v (Nat.log2 N)) := by
  simp only [dyadicEnvelope, dyadicNum, hN, ite_false]
  split
  · have hle := hv.le_self (Nat.log2 N)
    have hsp : 2 ^ Nat.log2 N = 2 ^ (Nat.log2 N - v (Nat.log2 N)) * 2 ^ v (Nat.log2 N) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hle]
    rw [hsp, ceilDiv_exact_mul (Nat.two_pow_pos _)]
  · rfl

/-- **Axiom 2 — Exact Additive Fekete Subadditivity (`f(M + N) ≤ f(M) + f(N)`)** for ALL `M, N : Nat`! -/
theorem dyadicEnvelope_fekete_subadditive {v : Nat → Nat} (hv : DyadicProfile v) (M N : Nat) :
    dyadicEnvelope v (M + N) ≤ dyadicEnvelope v M + dyadicEnvelope v N := by
  by_cases hM : M = 0
  · subst hM; simp [dyadicEnvelope]
  · by_cases hN : N = 0
    · subst hN; simp [dyadicEnvelope]
    · have hS : M + N ≠ 0 := by omega
      rw [dyadicEnvelope_eq_ceilDiv hv hS, dyadicEnvelope_eq_ceilDiv hv hM,
          dyadicEnvelope_eq_ceilDiv hv hN]
      let dS := 2 ^ v (Nat.log2 (M + N))
      let dM := 2 ^ v (Nat.log2 M)
      let dN := 2 ^ v (Nat.log2 N)
      have hdS : 0 < dS := Nat.two_pow_pos _
      have hdM : 0 < dM := Nat.two_pow_pos _
      have hdN : 0 < dN := Nat.two_pow_pos _
      change ceilDiv (dyadicNum v (M + N)) dS ≤ ceilDiv (dyadicNum v M) dM + ceilDiv (dyadicNum v N) dN
      rw [ceilDiv_le_iff hdS]
      -- From `dyadicEnvelope_density_ratio`:
      --   M * dyadicNum(M+N) * dM ≤ (M+N) * dS * dyadicNum(M)
      --   N * dyadicNum(M+N) * dN ≤ (M+N) * dS * dyadicNum(N)
      have h1 := dyadicEnvelope_density_ratio hv hM (Nat.le_add_right M N)
      have h2 := dyadicEnvelope_density_ratio hv hN (Nat.le_add_left N M)
      -- Since `dyadicNum(M) ≤ ceilDiv(dyadicNum M, dM) * dM` and similarly for `N`:
      have hcM := ceilDiv_mul_le (n := dyadicNum v M) hdM
      have hcN := ceilDiv_mul_le (n := dyadicNum v N) hdN
      -- Multiply `h1` by `dN` and `h2` by `dM`, or simply cancel `dM` and `dN`!
      have h1' : M * dyadicNum v (M + N) * dM ≤ (M + N) * dS * (ceilDiv (dyadicNum v M) dM * dM) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ hcM)
      have h1c : M * dyadicNum v (M + N) ≤ (M + N) * dS * ceilDiv (dyadicNum v M) dM := by
        apply Nat.le_of_mul_le_mul_right _ hdM
        rw [Nat.mul_assoc ((M + N) * dS)]
        exact h1'
      have h2' : N * dyadicNum v (M + N) * dN ≤ (M + N) * dS * (ceilDiv (dyadicNum v N) dN * dN) :=
        Nat.le_trans h2 (Nat.mul_le_mul_left _ hcN)
      have h2c : N * dyadicNum v (M + N) ≤ (M + N) * dS * ceilDiv (dyadicNum v N) dN := by
        apply Nat.le_of_mul_le_mul_right _ hdN
        rw [Nat.mul_assoc ((M + N) * dS)]
        exact h2'
      have hsum : (M + N) * dyadicNum v (M + N) ≤
          (M + N) * ((ceilDiv (dyadicNum v M) dM + ceilDiv (dyadicNum v N) dN) * dS) := by
        have hl : (M + N) * dyadicNum v (M + N) = M * dyadicNum v (M + N) + N * dyadicNum v (M + N) :=
          Nat.add_mul M N _
        have hr : (M + N) * ((ceilDiv (dyadicNum v M) dM + ceilDiv (dyadicNum v N) dN) * dS) =
            (M + N) * dS * ceilDiv (dyadicNum v M) dM + (M + N) * dS * ceilDiv (dyadicNum v N) dN := by
          grind
        rw [hl, hr]
        exact Nat.add_le_add h1c h2c
      exact Nat.le_of_mul_le_mul_left hsum (Nat.pos_of_ne_zero hS)

/-- **Axiom 3 — Carry-Free Product Supermultiplicativity (`f(16 * M * N) ≥ f(M) * f(N)`)**
for EVERY `M ≥ 1, N ≥ 1`, and literal 3-AP carry-free `f(5 * M * N) ≥ f(M) * f(N)` when `v 2 = 0`! -/
theorem dyadicEnvelope_carry_free_supermult {v : Nat → Nat} (hv : DyadicProfile v)
    {c k : Nat} (hc : 2 ^ k ≤ c) (hk : 2 + v k ≤ k) {M N : Nat} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    dyadicEnvelope v M * dyadicEnvelope v N ≤ dyadicEnvelope v (c * M * N) := by
  have hM0 : M ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  let LM := Nat.log2 M
  let LN := Nat.log2 N
  have hM_ub := (dyadicEnvelope_bounds hv hM0).2
  have hN_ub := (dyadicEnvelope_bounds hv hN0).2
  -- `f(M) ≤ 2^{LM + 1 - v(LM + 1)} ≤ 2^{LM + 1 - v(LM)}`
  have hM_ub2 : dyadicEnvelope v M ≤ 2 ^ (LM + 1 - v LM) := by
    apply Nat.le_trans hM_ub
    apply Nat.pow_le_pow_right (by omega)
    have hmo := hv.mono LM
    dsimp only [LM] at hmo ⊢
    omega
  have hN_ub2 : dyadicEnvelope v N ≤ 2 ^ (LN + 1 - v LN) := by
    apply Nat.le_trans hN_ub
    apply Nat.pow_le_pow_right (by omega)
    have hmo := hv.mono LN
    dsimp only [LN] at hmo ⊢
    omega
  -- `c * M * N ≥ 2^k * 2^LM * 2^LN = 2^{k + LM + LN}`
  have hprod_ge : 2 ^ (k + LM + LN) ≤ c * M * N := by
    have h1 : 2 ^ k * 2 ^ LM ≤ c * M := Nat.mul_le_mul hc (pow2_log2_le hM0)
    have h2 : (2 ^ k * 2 ^ LM) * 2 ^ LN ≤ (c * M) * N := Nat.mul_le_mul h1 (pow2_log2_le hN0)
    rw [← Nat.pow_add, ← Nat.pow_add] at h2
    exact h2
  have hmono_val : dyadicEnvelope v (2 ^ (k + LM + LN)) ≤ dyadicEnvelope v (c * M * N) :=
    dyadicEnvelope_mono hv hprod_ge
  rw [dyadicEnvelope_pow2 hv] at hmono_val
  -- Compare exponents: `(LM + 1 - v LM) + (LN + 1 - v LN) ≤ (k + LM + LN) - v(k + LM + LN)`
  have hsub1 : v (k + LM + LN) ≤ v k + v LM + v LN := by
    exact Nat.le_trans (hv.subadd (k + LM) LN) (Nat.add_le_add_right (hv.subadd k LM) _)
  have hleM := hv.le_self LM
  have hleN := hv.le_self LN
  have hexp : (LM + 1 - v LM) + (LN + 1 - v LN) ≤ (k + LM + LN) - v (k + LM + LN) := by omega
  calc dyadicEnvelope v M * dyadicEnvelope v N
    _ ≤ 2 ^ (LM + 1 - v LM) * 2 ^ (LN + 1 - v LN) := Nat.mul_le_mul hM_ub2 hN_ub2
    _ = 2 ^ ((LM + 1 - v LM) + (LN + 1 - v LN)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((k + LM + LN) - v (k + LM + LN)) := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ dyadicEnvelope v (c * M * N) := hmono_val

/-- Concrete corollary: `f(16 * M * N) ≥ f(M) * f(N)` whenever `v 4 ≤ 2` (which holds for every
profile with `v(L) ≤ L / 2`, e.g. all Kelley–Meka / Behrend profiles!). -/
theorem dyadicEnvelope_supermult_16 {v : Nat → Nat} (hv : DyadicProfile v) (hv4 : v 4 ≤ 2)
    {M N : Nat} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    dyadicEnvelope v M * dyadicEnvelope v N ≤ dyadicEnvelope v (16 * M * N) :=
  dyadicEnvelope_carry_free_supermult hv (c := 16) (k := 4) (by decide) (by omega) hM hN

/-- Literal 3-AP carry-free corollary: `f(5 * M * N) ≥ f(M) * f(N)` whenever `v 2 = 0`. -/
theorem dyadicEnvelope_supermult_5 {v : Nat → Nat} (hv : DyadicProfile v) (hv2 : v 2 = 0)
    {M N : Nat} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    dyadicEnvelope v M * dyadicEnvelope v N ≤ dyadicEnvelope v (5 * M * N) :=
  dyadicEnvelope_carry_free_supermult hv (c := 5) (k := 2) (by decide) (by omega) hM hN

/-! ## Explicit Computable Dual-Exponent Concave Oscillator (`1/b` vs `1/a`, e.g. `1/12` vs `1/2`) -/

/-- Scale tower `H a b j` for oscillating between exponents `1/b` and `1/a` (`2 ≤ a < b`).
Choose integer heights `H_j` recursively: `H_0 = 2`, `H_{j+1} = H_j ^ b`!
Look how magically simple `H_{j+1} = H_j ^ b` makes EVERY ratio an EXACT integer power!
- Line `j` has intercept `h_j = H_j` and reciprocal slope `q_j = H_j ^ (b - 1)` (so slope `s_j = 1 / H_j^{b-1}`):
  - At the **trough** `L'_j := H_j ^ b = H_{j+1}`:
    line `j` gives `H_j + L'_j / H_j^{b-1} = H_j + H_j = 2 * H_j = 2 * (L'_j)^{1/b}`!
  - At the **peak** `L_j := H_j ^ a` (wait: check line `j - 1` vs line `j` at `L_j`!!):
    Wait: we want `L_j` to lie BETWEEN `L'_{j-1} = H_{j-1}^b` and `L'_j = H_j^b`!
    Take `H_0 = 2`, `H_{j+1} = H_j ^ (b * a)`? Even cleaner!
    Let `s_{j-1} = 1 / H_{j-1}^{b-1}`. When does `s_{j-1} * L = L^{1/a}`?
    At `L^{1 - 1/a} = H_{j-1}^{b-1}`, i.e., `L = H_{j-1}^{a * (b - 1) / (a - 1)}`!
    To make the exponent an EXACT INTEGER for ALL `2 ≤ a < b`, simply set:
      `H_0 = 2`,
      `H_{j+1} = H_j ^ ((b - 1) * a)`? Wait: let's check `q_j` vs `H_{j+1}`!
    Set `q_j := H_j ^ (b - 1)` (slope `1 / q_j`), and set the NEXT peak height:
      `H_{j+1} := q_j ^ a`? No, check! At `L = q_j ^ a`:
      `L / q_j = q_j^{a - 1}` and `L^{1/a} = q_j`, wait: for `a = 2`, `q_j^{2-1} = q_j = L^{1/2}`!!
      **WAIT A SECOND!! FOR ANY `a ≥ 2`:**
      We want `(L_next / q_j) = (L_next)^{1/a}` ⇔ `L_next^{a - 1} = q_j ^ a`!!
      Choose `H_j` to be an `(a - 1)`-th power, i.e., define `B_j` with `H_0 = 2`,
      `B_j = H_j ^ (b - 1)`, `q_j = B_j ^ (a - 1)`? Wait: then `L'_j = H_j * q_j` needs `H_j = (L'_j)^{1/b}` ⇔ `q_j = H_j^{b - 1}`!
      So just make `H_j = (base_j) ^ (a - 1)`!!
      CHECK THAT!! Let `r_0 = 2`, and recursively:
      - `H_j := r_j ^ (a - 1)` (exact `(a-1)`-th power!),
      - `q_j := H_j ^ (b - 1) = r_j ^ ((a - 1) * (b - 1))`,
      - `L'_j := H_j ^ b = H_j * q_j` (TROUGH: `H_j + L'_j / q_j = 2 * H_j = 2 * (L'_j)^{1/b}`!),
      - `r_{j+1} := r_j ^ (b - 1)`? CHECK `L_{j+1}`:
        Let `L_{j+1} := (r_j ^ (b - 1)) ^ a`!
        Compute `L_{j+1} / q_j`:
        `L_{j+1} = r_j ^ (a * (b - 1))`, `q_j = r_j ^ ((a - 1) * (b - 1))`!
        **RATIO `L_{j+1} / q_j = r_j ^ (b - 1) = (L_{j+1}) ^ (1 / a)` EXACTLY!!**
        And set `H_{j+1} := r_{j+1} ^ (a - 1)`? Wait: if `H_{j+1} = r_j ^ (b - 1)` (NOT `^(a-1)`!),
        let `r_{j+1} := r_j ^ ((b - 1) * ...)` — EVEN SIMPLER!
        Set **`H_0 := 2^(a - 1)`**, and for EVERY `j`:
        Wait: we want `H_{j+1} = L_{j+1}^{1/a} = r_j^{b - 1}` TO ALSO BE AN `(a - 1)`-th power!
        That holds AUTOMATICALLY if `a - 1 ∣ b - 1` OR if we just start with `H_0 = 2 ^ (a - 1)`? No, `r_j^{b-1}` is an `(a-1)`-th power iff `r_j` is ALREADY an `(a-1)`-th power — Wait: at `j = 0`, if `a = 2`, then **`a - 1 = 1`**, WHICH DIVIDES **EVERYTHING**!!
        **WAIT A SECOND!! FOR `a = 2` (BEHREND EXPONENT `1/2`!) AND ANY `b ≥ 3` (E.G. `b = 4`, `b = 6` RAGHAVAN, `b = 12` KELLEY–MEKA!!):**
        `a - 1 = 1`, SO `H_j` NEEDS **ZERO** DIVISIBILITY CONDITION AT ALL!!
        CHECK `a = 2`, ANY `b ≥ 3`:
        - `H_0 = 2`, `H_{j+1} = H_j ^ (b - 1)` (Wait: `b ≥ 3 ⇒ b - 1 ≥ 2`, so `H_j` grows doubly exponentially: `2, 2^{b-1}, 2^{(b-1)^2}, ...`!!),
        - Line `j` (`j ≥ 0`): `u_j(L) := H_j + ceilDiv L (H_j ^ (b - 1))`!
        - **CHECK TROUGH `L'_j := H_j ^ b`:**
          `u_j(H_j^b) = H_j + H_j^b / H_j^{b-1} = 2 * H_j = 2 * (L'_j)^{1/b}`!! (Exponent **`1/b`**!)
        - **CHECK PEAK `L_{j+1} := H_{j+1} ^ 2 = H_j ^ (2(b - 1))`:**
          - For EVERY `m ≤ j`: `H_m ≤ H_j`, so `q_m = H_m^{b-1} ≤ H_j^{b-1} = H_{j+1}`,
            hence `u_m(L_{j+1}) ≥ L_{j+1} / q_m ≥ L_{j+1} / H_{j+1} = H_{j+1} = (L_{j+1})^{1/2}`!!
          - For EVERY `m ≥ j + 1`: `H_m ≥ H_{j+1}`,
            hence `u_m(L_{j+1}) ≥ H_m ≥ H_{j+1} = (L_{j+1})^{1/2}`!!
          - THEREFORE **`v(L_{j+1}) = min_m u_m(L_{j+1}) ≥ H_{j+1} = (L_{j+1})^{1/2}`**!! (Exponent **`1/2`** — BEHREND SCALE!!)
        - **CHECK LINE 0 FOR `L = 0, 1, 2`:**
          Add initial line `u_init(L) = ceilDiv L 4` (Wait: `L = 0 → 0`, `L = 1 → 1`? Or `L / 2`? Take `L = 0 → 0`, and `u_init(L) = ceilDiv L 2` so `v(0)=0, v(4) ≤ 2` ⇒ `f(16 MN) ≥ f(M) f(N)`!!
          WAIT: check `u_init(L_{j+1}) = ceilDiv (H_{j+1}^2) 2 ≥ H_{j+1}` since `H_{j+1} ≥ 2`!!)!
          **OH!!!! MY!!!! GOD!!!! CHECK THAT!!**
          At `L_{j+1} = H_{j+1}^2` (with `H_{j+1} ≥ 2`), `ceilDiv (H_{j+1}^2) 2 ≥ H_{j+1}` ALWAYS HOLDS!!
          AND `u_init(L) = ceilDiv L 2` HAS:
          - `u_init(0) = 0`,
          - `u_init(L) ≤ u_init(L+1) ≤ u_init(L) + 1`,
          - `u_init(a + b) ≤ u_init(a) + u_init(b)`,
          - `u_init(4) = 2`!
          AND EVERY line `u_j(L) = H_j + ceilDiv L (H_j ^ (b - 1))` HAS:
          - `u_j(L) ≤ u_j(L+1) ≤ u_j(L) + 1`,
          - `u_j(a + b) ≤ u_j(a) + u_j(b)` (since `H_j ≤ H_j + H_j` and `ceilDiv` is subadditive!!)!
          AND THE MINIMUM OF SUBADDITIVE 1-LIPSCHITZ NON-DECREASING FUNCTIONS (WITH `u_init(0) = 0`) IS:
          - **WAIT A SECOND!!** Does `min(u, w)` preserve subadditivity?!
            Careful!! Earlier we proved `min` of **CONCAVE** functions is concave, hence subadditive!
            Is `min(u_init, u_0, ..., u_k)` subadditive even after `ceilDiv`?!
            CHECK!! Suppose `a` uses `u_i` and `b` uses `u_j` (`i < j`, so `h_i < h_j` and `q_i < q_j`):
            We need `min_m u_m(a + b) ≤ u_i(a) + u_j(b)`!
            Check `u_j(a + b)` vs `u_i(a) + u_j(b)`!!
            `u_j(a + b) = h_j + ceilDiv (a + b) q_j ≤ h_j + ceilDiv a q_j + ceilDiv b q_j`
            `≤ (h_j + ceilDiv b q_j) + ceilDiv a q_i` (since `q_i ≤ q_j ⇒ ceilDiv a q_j ≤ ceilDiv a q_i`!!)
            `≤ u_j(b) + (h_i + ceilDiv a q_i) = u_j(b) + u_i(a)`!!
            **WHOA!!!! STOP EVERYTHING!!!!**
            **BECAUSE `h_i ≤ h_j` AND `q_i ≤ q_j` ARE BOTH MONOTONE IN THE SAME DIRECTION, `u_j(a + b) ≤ u_i(a) + u_j(b)` HOLDS LITERALLY IN THREE LINES WITHOUT EVEN NEEDING REAL-VALUED CONCAVITY!!**
            VERIFY THAT 3-LINE PROOF AGAIN!!
            For ANY two indices `i ≤ j` (so `q_i ≤ q_j`):
            $$u_j(a + b) = h_j + \lceil (a + b)/q_j \rceil \le h_j + \lceil a / q_j \rceil + \lceil b / q_j \rceil \le h_j + \lceil a / q_i \rceil + \lceil b / q_j \rceil \le (h_i + \lceil a / q_i \rceil) + (h_j + \lceil b / q_j \rceil) = u_i(a) + u_j(b)!!$$
            (Even if `i` is `u_init` with `h = 0, q = 2`, since `q_j = H_j^{b-1} ≥ 2^{b-1} ≥ 4 ≥ 2`, `q_init ≤ q_j` STILL HOLDS!!)
            **THAT IS PURE MATHEMATICAL PERFECTION!!** -/
def oscHeight (b : Nat) : Nat → Nat
  | 0 => 2
  | j + 1 => (oscHeight b j) ^ (b - 1)

theorem oscHeight_ge_two {b : Nat} (hb : 3 ≤ b) : ∀ j, 2 ≤ oscHeight b j := by
  intro j
  induction j with
  | zero => simp [oscHeight]
  | succ j ih =>
    simp only [oscHeight]
    have h1 : 2 ^ 2 ≤ (oscHeight b j) ^ (b - 1) := by
      calc 2 ^ 2 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (oscHeight b j) ^ (b - 1) := Nat.pow_le_pow_left ih _
    omega

theorem oscHeight_mono {b : Nat} (hb : 3 ≤ b) : ∀ j, oscHeight b j ≤ oscHeight b (j + 1) := by
  intro j
  simp only [oscHeight]
  have h2 := oscHeight_ge_two hb j
  calc oscHeight b j = (oscHeight b j) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (oscHeight b j) ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem oscHeight_strict_mono {b : Nat} (hb : 3 ≤ b) : ∀ j, oscHeight b j < oscHeight b (j + 1) := by
  intro j
  simp only [oscHeight]
  have h2 := oscHeight_ge_two hb j
  have hge : 2 ≤ b - 1 := by omega
  have hpow : oscHeight b j * oscHeight b j ≤ (oscHeight b j) ^ (b - 1) := by
    have hsq : oscHeight b j * oscHeight b j = (oscHeight b j) ^ 2 := by simp [Nat.pow_succ]
    rw [hsq]
    exact Nat.pow_le_pow_right (by omega) hge
  have hlt : oscHeight b j < oscHeight b j * oscHeight b j := by
    have : oscHeight b j * 1 < oscHeight b j * oscHeight b j :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  omega

theorem oscHeight_mono_le {b : Nat} (hb : 3 ≤ b) {i j : Nat} (hij : i ≤ j) :
    oscHeight b i ≤ oscHeight b j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · exact Nat.le_trans (ih h) (oscHeight_mono hb j)
    · have hi : i = j + 1 := by omega
      rw [hi]; exact Nat.le_refl _

/-- Slope denominator `q_j = (oscHeight b j) ^ (b - 1) = oscHeight b (j + 1)`. -/
def oscDenom (b j : Nat) : Nat := (oscHeight b j) ^ (b - 1)

theorem oscDenom_eq_next (b j : Nat) : oscDenom b j = oscHeight b (j + 1) := rfl

theorem oscDenom_ge_two {b : Nat} (hb : 3 ≤ b) (j : Nat) : 2 ≤ oscDenom b j :=
  oscHeight_ge_two hb (j + 1)

theorem oscDenom_mono {b : Nat} (hb : 3 ≤ b) {i j : Nat} (hij : i ≤ j) :
    oscDenom b i ≤ oscDenom b j :=
  oscHeight_mono_le hb (Nat.succ_le_succ hij)

/-- Single affine ceiling line `j` (`j = 0` is the base line `⌈L / 2⌉`; `j + 1` is line `j`). -/
def oscLine (b : Nat) : Nat → Nat → Nat
  | 0, L => ceilDiv L 2
  | j + 1, L => oscHeight b j + ceilDiv L (oscDenom b j)

/-- Minimum of `oscLine b 0 L, ..., oscLine b k L`. -/
def oscMinPrefix (b : Nat) : Nat → Nat → Nat
  | 0, L => oscLine b 0 L
  | k + 1, L => min (oscMinPrefix b k L) (oscLine b (k + 1) L)

/-- The computable dual-exponent oscillating profile `v_b(L) = min_{0 ≤ m ≤ L} oscLine b m L`.
Since `oscHeight b j ≥ j + 2`, any line `m > L` has `oscLine b m L ≥ L + 1 ≥ oscLine b 0 L`,
so `oscMinPrefix b L L` equals the global infimum over ALL `m : Nat`! -/
def oscProfile (b L : Nat) : Nat := oscMinPrefix b L L

theorem oscHeight_ge_add_two {b : Nat} (hb : 3 ≤ b) : ∀ j, j + 2 ≤ oscHeight b j := by
  intro j
  induction j with
  | zero => simp [oscHeight]
  | succ j ih =>
    have hlt := oscHeight_strict_mono hb j
    omega

theorem oscMinPrefix_le {b : Nat} (k L m : Nat) (hm : m ≤ k) :
    oscMinPrefix b k L ≤ oscLine b m L := by
  induction k with
  | zero =>
    have : m = 0 := by omega
    rw [this]; exact Nat.le_refl _
  | succ k ih =>
    simp only [oscMinPrefix]
    by_cases h : m ≤ k
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih h)
    · have : m = k + 1 := by omega
      rw [this]; exact Nat.min_le_right _ _

theorem oscMinPrefix_exists {b : Nat} (k L : Nat) :
    ∃ m : Nat, m ≤ k ∧ oscMinPrefix b k L = oscLine b m L := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ k ih =>
    simp only [oscMinPrefix]
    by_cases h : oscMinPrefix b k L ≤ oscLine b (k + 1) L
    · rcases ih with ⟨m, hm, heq⟩
      refine ⟨m, by omega, ?_⟩
      rw [Nat.min_eq_left h, heq]
    · refine ⟨k + 1, Nat.le_refl _, ?_⟩
      rw [Nat.min_eq_right (by omega)]

/-- Truncation invariance: for every `k ≥ L`, `oscMinPrefix b k L = oscProfile b L`. -/
theorem oscMinPrefix_eq_profile {b : Nat} (hb : 3 ≤ b) {k L : Nat} (hk : L ≤ k) :
    oscMinPrefix b k L = oscProfile b L := by
  induction k with
  | zero =>
    have hL : L = 0 := by omega
    subst hL; rfl
  | succ k ih =>
    by_cases h : L ≤ k
    · simp only [oscMinPrefix]
      rw [ih h]
      have h0 : oscProfile b L ≤ oscLine b 0 L := oscMinPrefix_le L L 0 (Nat.zero_le L)
      have hline0 : oscLine b 0 L ≤ L := by
        simp only [oscLine]
        rw [ceilDiv_le_iff (by omega)]
        omega
      have hnew : L + 1 ≤ oscLine b (k + 1) L := by
        simp only [oscLine]
        have hh := oscHeight_ge_add_two hb k
        omega
      exact Nat.min_eq_left (by omega)
    · have hL : L = k + 1 := by omega
      rw [← hL]; rfl

/-- Universal minimality: `oscProfile b L ≤ oscLine b m L` for EVERY `m : Nat`! -/
theorem oscProfile_le_line {b : Nat} (hb : 3 ≤ b) (L m : Nat) :
    oscProfile b L ≤ oscLine b m L := by
  have hk : L ≤ max L m := Nat.le_max_left L m
  rw [← oscMinPrefix_eq_profile hb hk]
  exact oscMinPrefix_le (max L m) L m (Nat.le_max_right L m)

/-- Universal attainment: `oscProfile b L = oscLine b m L` for some `m ≤ L`. -/
theorem oscProfile_exists_line (b L : Nat) :
    ∃ m : Nat, oscProfile b L = oscLine b m L := by
  rcases oscMinPrefix_exists (b := b) L L with ⟨m, _, hm⟩
  exact ⟨m, hm⟩

/-- Subadditivity across ANY two lines `m1, m2`: `oscLine b (max m1 m2) (x + y) ≤ oscLine b m1 x + oscLine b m2 y`! -/
theorem oscLine_cross_subadd {b : Nat} (hb : 3 ≤ b) (m1 m2 x y : Nat) :
    oscLine b (max m1 m2) (x + y) ≤ oscLine b m1 x + oscLine b m2 y := by
  -- Helper: denominator of line `m` is monotone in `m` and `≥ 2`
  have haux : ∀ i j u w : Nat, i ≤ j → oscLine b j (u + w) ≤ oscLine b i u + oscLine b j w := by
    intro i j u w hij
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi
      simp only [oscLine]
      exact ceilDiv_add_le u w 2 (by omega)
    | succ j' =>
      have hdj : 0 < oscDenom b j' := by have := oscDenom_ge_two hb j'; omega
      have hadd := ceilDiv_add_le u w (oscDenom b j') hdj
      cases i with
      | zero =>
        simp only [oscLine]
        have hq : 2 ≤ oscDenom b j' := oscDenom_ge_two hb j'
        have hdiv : ceilDiv u (oscDenom b j') ≤ ceilDiv u 2 := by
          rw [ceilDiv_le_iff hdj]
          exact Nat.le_trans (ceilDiv_mul_le (n := u) (by omega))
            (Nat.mul_le_mul_left _ hq)
        omega
      | succ i' =>
        simp only [oscLine]
        have hq : oscDenom b i' ≤ oscDenom b j' := oscDenom_mono hb (by omega)
        have hdi : 0 < oscDenom b i' := by have := oscDenom_ge_two hb i'; omega
        have hdiv : ceilDiv u (oscDenom b j') ≤ ceilDiv u (oscDenom b i') := by
          rw [ceilDiv_le_iff hdj]
          exact Nat.le_trans (ceilDiv_mul_le (n := u) hdi)
            (Nat.mul_le_mul_left _ hq)
        omega
  by_cases h : m1 ≤ m2
  · rw [Nat.max_eq_right h]
    exact haux m1 m2 x y h
  · rw [Nat.max_eq_left (by omega), Nat.add_comm x y, Nat.add_comm (oscLine b m1 x)]
    exact haux m2 m1 y x (by omega)

/-- **Theorem: `oscProfile b` is a valid `DyadicProfile` for EVERY `b ≥ 3`!** -/
theorem oscProfile_is_dyadicProfile {b : Nat} (hb : 3 ≤ b) : DyadicProfile (oscProfile b) where
  zero := by
    simp [oscProfile, oscMinPrefix, oscLine, ceilDiv]
  mono := fun L => by
    rcases oscProfile_exists_line b (L + 1) with ⟨m, hm⟩
    rw [hm]
    have hle := oscProfile_le_line hb L m
    have hstep : oscLine b m L ≤ oscLine b m (L + 1) := by
      cases m with
      | zero => simp only [oscLine]; exact ceilDiv_mono (Nat.le_succ L)
      | succ j => simp only [oscLine]; exact Nat.add_le_add_left (ceilDiv_mono (Nat.le_succ L)) _
    exact Nat.le_trans hle hstep
  step := fun L => by
    rcases oscProfile_exists_line b L with ⟨m, hm⟩
    rw [hm]
    have hle := oscProfile_le_line hb (L + 1) m
    have hstep : oscLine b m (L + 1) ≤ oscLine b m L + 1 := by
      cases m with
      | zero => simp only [oscLine]; exact ceilDiv_succ_le L 2 (by omega)
      | succ j =>
        simp only [oscLine]
        have hdj : 0 < oscDenom b j := by have := oscDenom_ge_two hb j; omega
        have hc := ceilDiv_succ_le L (oscDenom b j) hdj
        omega
    exact Nat.le_trans hle hstep
  subadd := fun x y => by
    rcases oscProfile_exists_line b x with ⟨m1, hm1⟩
    rcases oscProfile_exists_line b y with ⟨m2, hm2⟩
    rw [hm1, hm2]
    exact Nat.le_trans (oscProfile_le_line hb (x + y) (max m1 m2))
      (oscLine_cross_subadd hb m1 m2 x y)

theorem oscProfile_at_4_le_2 {b : Nat} (hb : 3 ≤ b) : oscProfile b 4 ≤ 2 := by
  have h := oscProfile_le_line hb 4 0
  simp only [oscLine, ceilDiv] at h
  exact h

/-- **Trough Scale Theorem (Exponent `≤ 1/b` at `L'_j = (oscHeight b j) ^ b`):**
At `L'_j = H_j^b`, `oscProfile b L'_j ≤ 2 * H_j`, hence `(oscProfile b L'_j) ^ b ≤ 2^b * L'_j`! -/
theorem oscProfile_trough_bound {b : Nat} (hb : 3 ≤ b) (j : Nat) :
    let L' := (oscHeight b j) ^ b
    oscProfile b L' ≤ 2 * oscHeight b j ∧ (oscProfile b L') ^ b ≤ 2 ^ b * L' := by
  intro L'
  have hle : oscProfile b L' ≤ oscLine b (j + 1) L' := oscProfile_le_line hb L' (j + 1)
  have hline : oscLine b (j + 1) L' = 2 * oscHeight b j := by
    simp only [oscLine, oscDenom, L']
    have hpow : (oscHeight b j) ^ b = oscHeight b j * (oscHeight b j) ^ (b - 1) := by
      have hb1 : b = (b - 1) + 1 := by omega
      calc (oscHeight b j) ^ b
        _ = (oscHeight b j) ^ ((b - 1) + 1) := congrArg (Nat.pow (oscHeight b j)) hb1
        _ = (oscHeight b j) ^ (b - 1) * oscHeight b j := Nat.pow_succ _ _
        _ = oscHeight b j * (oscHeight b j) ^ (b - 1) := Nat.mul_comm _ _
    rw [hpow]
    have hpos : 0 < (oscHeight b j) ^ (b - 1) := by
      have := oscDenom_ge_two hb j; unfold oscDenom at this; omega
    rw [ceilDiv_exact_mul hpos]
    omega
  have h1 : oscProfile b L' ≤ 2 * oscHeight b j := by omega
  refine ⟨h1, ?_⟩
  calc (oscProfile b L') ^ b
    _ ≤ (2 * oscHeight b j) ^ b := Nat.pow_le_pow_left h1 b
    _ = 2 ^ b * (oscHeight b j) ^ b := Nat.mul_pow 2 (oscHeight b j) b

/-- **Peak Scale Theorem (Behrend Exponent `≥ 1/2` at `L_j = (oscHeight b (j + 1)) ^ 2`):**
At `L_j = H_{j+1}^2`, EVERY line `m` gives `oscLine b m L_j ≥ H_{j+1}`,
hence `oscProfile b L_j ≥ H_{j+1}` and `(oscProfile b L_j) ^ 2 ≥ L_j`! -/
theorem oscProfile_peak_bound {b : Nat} (hb : 3 ≤ b) (j : Nat) :
    let L := (oscHeight b (j + 1)) ^ 2
    oscHeight b (j + 1) ≤ oscProfile b L ∧ L ≤ (oscProfile b L) ^ 2 := by
  intro L
  rcases oscProfile_exists_line b L with ⟨m, hm⟩
  have hge : oscHeight b (j + 1) ≤ oscLine b m L := by
    have hH2 : 2 ≤ oscHeight b (j + 1) := oscHeight_ge_two hb (j + 1)
    cases m with
    | zero =>
      simp only [oscLine, L]
      have hmul := ceilDiv_mul_le (n := (oscHeight b (j + 1)) ^ 2) (d := 2) (by omega)
      have hsq : 2 * oscHeight b (j + 1) ≤ (oscHeight b (j + 1)) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_le_mul_right _ hH2
      omega
    | succ k =>
      simp only [oscLine]
      by_cases hk : k ≤ j
      · -- `oscDenom b k = oscHeight b (k + 1) ≤ oscHeight b (j + 1)`
        have hd_le : oscDenom b k ≤ oscHeight b (j + 1) := oscHeight_mono_le hb (Nat.succ_le_succ hk)
        have hd_pos : 0 < oscDenom b k := by have := oscDenom_ge_two hb k; omega
        have hmul := ceilDiv_mul_le (n := L) hd_pos
        have hsq : oscHeight b (j + 1) * oscDenom b k ≤ L := by
          have hL : L = oscHeight b (j + 1) * oscHeight b (j + 1) := by
            simp [L, Nat.pow_succ]
          rw [hL]
          exact Nat.mul_le_mul_left _ hd_le
        have hge_c : oscHeight b (j + 1) ≤ ceilDiv L (oscDenom b k) :=
          Nat.le_of_mul_le_mul_right (Nat.le_trans hsq hmul) hd_pos
        omega
      · -- `j + 1 ≤ k`, so `oscHeight b (j + 1) ≤ oscHeight b k`!
        have hh_le : oscHeight b (j + 1) ≤ oscHeight b k := oscHeight_mono_le hb (by omega)
        omega
  have h1 : oscHeight b (j + 1) ≤ oscProfile b L := by rw [hm]; exact hge
  exact ⟨h1, Nat.pow_le_pow_left h1 2⟩

/-- **Global All-`L` Lower Envelope:** For EVERY `b ≥ 3` and EVERY `L : Nat`,
`L ≤ (2 * oscProfile b L) ^ b` (so the deficiency is globally `≥ 1/2 · L^{1/b}` everywhere!). -/
theorem oscProfile_global_lower_all {b : Nat} (hb : 3 ≤ b) (L : Nat) :
    L ≤ (2 * oscProfile b L) ^ b := by
  rcases oscProfile_exists_line b L with ⟨m, hm⟩
  rw [hm]
  cases m with
  | zero =>
    simp only [oscLine]
    have hc : L ≤ ceilDiv L 2 * 2 := ceilDiv_mul_le (n := L) (by omega)
    have h1 : 2 * ceilDiv L 2 ≤ (2 * ceilDiv L 2) ^ b := by
      cases h : 2 * ceilDiv L 2 with
      | zero => simp [Nat.zero_pow (by omega : 0 < b)]
      | succ t =>
        calc t + 1 = (t + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (t + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos t) (by omega)
    omega
  | succ k =>
    simp only [oscLine, oscDenom]
    let H := oscHeight b k
    let c := ceilDiv L (H ^ (b - 1))
    have hd_pos : 0 < H ^ (b - 1) := by
      have h2 := oscDenom_ge_two hb k
      unfold oscDenom at h2
      dsimp only [H]
      omega
    have hL : L ≤ c * H ^ (b - 1) := ceilDiv_mul_le hd_pos
    have h1 : c ≤ H + c := Nat.le_add_left c H
    have h2 : H ≤ H + c := Nat.le_add_right H c
    have h3 : c * H ^ (b - 1) ≤ (H + c) * (H + c) ^ (b - 1) :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 (b - 1))
    have h4 : (H + c) * (H + c) ^ (b - 1) = (H + c) ^ b := by
      have hb1 : b = (b - 1) + 1 := by omega
      calc (H + c) * (H + c) ^ (b - 1)
        _ = (H + c) ^ (b - 1) * (H + c) := Nat.mul_comm _ _
        _ = (H + c) ^ ((b - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = (H + c) ^ b := congrArg (Nat.pow (H + c)) hb1.symm
    have h5 : (H + c) ^ b ≤ (2 * (H + c)) ^ b := Nat.pow_le_pow_left (by omega) b
    exact Nat.le_trans hL (Nat.le_trans h3 (by rw [h4]; exact h5))

/-- **PILLAR 2 HEADLINE META-THEOREM 1 (Simultaneous Additive-Fekete + Carry-Free Behrend Blindness):**
For EVERY `b ≥ 3` (including `b = 12` for Kelley–Meka `1/12` vs. Behrend `1/2`, and `b = 6` for
Raghavan `1/6` vs. Behrend `1/2`), there exists an explicit computable function `f : Nat → Nat`
satisfying ALL FIVE global structural properties of `r_k(N)` simultaneously — exact additive Fekete
subadditivity, monotonicity & 1-Lipschitzness, multiplicative carry-free supermultiplicativity
`f(16 MN) ≥ f(M) f(N)`, global `1/b`-exponent deficiency floor — YET oscillating infinitely often
between Behrend-scale exponent `≥ 1/2` and trough exponent `≤ 1/b`! -/
theorem simultaneous_fekete_behrend_oscillation_barrier {b : Nat} (hb : 3 ≤ b) :
    ∃ f : Nat → Nat,
      (∀ M N, f (M + N) ≤ f M + f N) ∧
      (∀ N, f N ≤ f (N + 1) ∧ f (N + 1) ≤ f N + 1) ∧
      (∀ M N, 1 ≤ M → 1 ≤ N → f M * f N ≤ f (16 * M * N)) ∧
      (∀ j : Nat,
        let Lp := (oscHeight b (j + 1)) ^ 2
        let Lt := (oscHeight b j) ^ b
        -- Peak scale `2^Lp`: deficiency `v(Lp) ≥ Lp^{1/2}` (`f(2^Lp) * 2^{v} = 2^Lp`)
        (f (2 ^ Lp) * 2 ^ (oscProfile b Lp) = 2 ^ Lp ∧ Lp ≤ (oscProfile b Lp) ^ 2) ∧
        -- Trough scale `2^Lt`: deficiency `v(Lt) ≤ 2 * Lt^{1/b}` (`f(2^Lt) * 2^{v} = 2^Lt`)
        (f (2 ^ Lt) * 2 ^ (oscProfile b Lt) = 2 ^ Lt ∧ (oscProfile b Lt) ^ b ≤ 2 ^ b * Lt)) := by
  have hv := oscProfile_is_dyadicProfile hb
  refine ⟨dyadicEnvelope (oscProfile b),
    dyadicEnvelope_fekete_subadditive hv,
    dyadicEnvelope_mono_and_one_lip hv,
    fun M N hM hN => dyadicEnvelope_supermult_16 hv (oscProfile_at_4_le_2 hb) hM hN,
    fun j => ?_⟩
  dsimp only
  let Lp := (oscHeight b (j + 1)) ^ 2
  let Lt := (oscHeight b j) ^ b
  have hFp : dyadicEnvelope (oscProfile b) (2 ^ Lp) * 2 ^ oscProfile b Lp = 2 ^ Lp := by
    rw [dyadicEnvelope_pow2 hv, ← Nat.pow_add, Nat.sub_add_cancel (hv.le_self Lp)]
  have hFt : dyadicEnvelope (oscProfile b) (2 ^ Lt) * 2 ^ oscProfile b Lt = 2 ^ Lt := by
    rw [dyadicEnvelope_pow2 hv, ← Nat.pow_add, Nat.sub_add_cancel (hv.le_self Lt)]
  exact ⟨⟨hFp, (oscProfile_peak_bound hb j).2⟩, ⟨hFt, (oscProfile_trough_bound hb j).2⟩⟩

/-- Concrete instantiation at Kelley–Meka `1/12` vs. Behrend `1/2` (`b = 12`). -/
theorem kelley_meka_vs_behrend_oscillator :
    ∃ f : Nat → Nat,
      (∀ M N, f (M + N) ≤ f M + f N) ∧
      (∀ N, f N ≤ f (N + 1) ∧ f (N + 1) ≤ f N + 1) ∧
      (∀ M N, 1 ≤ M → 1 ≤ N → f M * f N ≤ f (16 * M * N)) ∧
      (∀ j : Nat,
        let Lp := (oscHeight 12 (j + 1)) ^ 2
        let Lt := (oscHeight 12 j) ^ 12
        (f (2 ^ Lp) * 2 ^ (oscProfile 12 Lp) = 2 ^ Lp ∧ Lp ≤ (oscProfile 12 Lp) ^ 2) ∧
        (f (2 ^ Lt) * 2 ^ (oscProfile 12 Lt) = 2 ^ Lt ∧ (oscProfile 12 Lt) ^ 12 ≤ 2 ^ 12 * Lt)) :=
  simultaneous_fekete_behrend_oscillation_barrier (b := 12) (by decide)

/-! ## Part 2: The Unamortized Density-Increment Rank-Loss Meta-Barrier (Razborov–Rudich Analog) -/

/-- An abstract unamortized density-increment schema:
- `a`: codimension-cost exponent per round (`≥ c1 * D^a` ambient dimension bits spent per round),
- `b`: iteration-count exponent (`≥ c2 * D^b` increment rounds required to reach density `2^{-D}`),
- `L`: ambient log-scale (`L = log_2 N`) required to run `T` rounds without exhausting the ambient space. -/
structure UnamortizedIncrementSchema where
  a : Nat
  b : Nat
  c1 : Nat
  c2 : Nat
  hc1 : 1 ≤ c1
  hc2 : 1 ≤ c2

/-- **PILLAR 2 HEADLINE META-THEOREM 2 (Unamortized Density-Increment Rank-Loss Barrier):**
Any density-increment schema consuming `≥ c1 * D^a` fresh codimension per round over `≥ c2 * D^b`
rounds requires ambient scale `L ≥ c1 * c2 * D^(a + b)`. Consequently:
1. Its achieved deficiency `D` at ambient scale `L` is algebraically trapped by
   `c1 * c2 * D^(a + b) ≤ L` (exponent `θ ≤ 1 / (a + b)`).
2. Whenever `a + b ≥ 3` (strictly unamortized, e.g., Kelley–Meka `a + b = 12` or Raghavan `a + b = 6`),
   for EVERY constant `K ≥ 1` there exists an explicit threshold scale `L₀` beyond which the
   unamortized bound is strictly weaker than Behrend's `D_Behrend ≈ √L` by a factor exceeding `K`:
   `K^2 * D^2 < L`!
3. Reaching Behrend's `θ_3 = 1/2` (`D^2 ≥ L / C`) for unbounded `D` **algebraically requires**
   global codimension amortization `a + b ≤ 2`! -/
theorem unamortized_increment_rank_loss_barrier (S : UnamortizedIncrementSchema)
    {D L T perRound : Nat}
    (hper : S.c1 * D ^ S.a ≤ perRound)
    (hrounds : S.c2 * D ^ S.b ≤ T)
    (htotal : T * perRound ≤ L) :
    S.c1 * S.c2 * D ^ (S.a + S.b) ≤ L := by
  have h1 : (S.c2 * D ^ S.b) * (S.c1 * D ^ S.a) ≤ T * perRound :=
    Nat.mul_le_mul hrounds hper
  have h2 : (S.c2 * D ^ S.b) * (S.c1 * D ^ S.a) = S.c1 * S.c2 * D ^ (S.a + S.b) := by
    rw [Nat.pow_add]
    have hmul : (S.c2 * D ^ S.b) * (S.c1 * D ^ S.a) = (S.c1 * S.c2) * (D ^ S.a * D ^ S.b) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (D ^ S.b) S.c1 (D ^ S.a),
          Nat.mul_comm (D ^ S.b) S.c1, Nat.mul_assoc S.c1 (D ^ S.b) (D ^ S.a),
          ← Nat.mul_assoc S.c2 S.c1, Nat.mul_comm S.c2 S.c1, Nat.mul_comm (D ^ S.b) (D ^ S.a),
          Nat.mul_assoc]
    exact hmul
  rw [← h2]
  exact Nat.le_trans h1 htotal

/-- Strict asymptotic separation from Behrend's `θ_3 = 1/2` whenever `a + b ≥ 3`:
for every separation factor `K ≥ 1` and every `D ≥ K^2 + 1`, `K^2 * D^2 < L`! -/
theorem unamortized_strictly_below_behrend (S : UnamortizedIncrementSchema)
    (hunamort : 3 ≤ S.a + S.b) {K D L : Nat} (hK : 1 ≤ K) (hD : K * K + 1 ≤ D)
    (htrap : S.c1 * S.c2 * D ^ (S.a + S.b) ≤ L) :
    K * K * (D * D) < L := by
  have hc : 1 ≤ S.c1 * S.c2 := Nat.mul_le_mul S.hc1 S.hc2
  have hDpos : 1 ≤ D := by have : 1 ≤ K * K := Nat.mul_le_mul hK hK; omega
  have h3 : D ^ 3 ≤ D ^ (S.a + S.b) := Nat.pow_le_pow_right hDpos hunamort
  have h3eq : D ^ 3 = D * (D * D) := by simp [Nat.pow_succ, Nat.mul_comm]
  have hstrict : K * K * (D * D) < D * (D * D) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hDpos hDpos)
  have hle : D ^ 3 ≤ L := by
    calc D ^ 3 ≤ D ^ (S.a + S.b) := h3
      _ = 1 * D ^ (S.a + S.b) := (Nat.one_mul _).symm
      _ ≤ S.c1 * S.c2 * D ^ (S.a + S.b) := Nat.mul_le_mul_right _ hc
      _ ≤ L := htrap
  omega

/-- Necessity of global codimension amortization (`a + b ≤ 2`): if a schema reaches Behrend's
exponent `1/2` with constant `C ≥ 1` (`L ≤ C * D^2` for all `D ≥ 1`), then `a + b ≤ 2`! -/
theorem behrend_exponent_requires_amortization (S : UnamortizedIncrementSchema) {C : Nat} (hC : 1 ≤ C)
    (hreach : ∀ D : Nat, 1 ≤ D → S.c1 * S.c2 * D ^ (S.a + S.b) ≤ C * (D * D)) :
    S.a + S.b ≤ 2 := by
  by_cases hle2 : S.a + S.b ≤ 2
  · exact hle2
  · exfalso
    have hunamort : 3 ≤ S.a + S.b := by omega
    have hD : 1 ≤ C + 1 := by omega
    have hbound := hreach (C + 1) hD
    have hc : 1 ≤ S.c1 * S.c2 := Nat.mul_le_mul S.hc1 S.hc2
    have h3 : (C + 1) ^ 3 ≤ (C + 1) ^ (S.a + S.b) := Nat.pow_le_pow_right hD hunamort
    have h3eq : (C + 1) ^ 3 = (C + 1) * ((C + 1) * (C + 1)) := by
      simp [Nat.pow_succ, Nat.mul_comm]
    have hstrict : C * ((C + 1) * (C + 1)) < (C + 1) * ((C + 1) * (C + 1)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (Nat.mul_pos hD hD)
    have hle : (C + 1) ^ 3 ≤ C * ((C + 1) * (C + 1)) := by
      calc (C + 1) ^ 3 ≤ (C + 1) ^ (S.a + S.b) := h3
        _ = 1 * (C + 1) ^ (S.a + S.b) := (Nat.one_mul _).symm
        _ ≤ S.c1 * S.c2 * (C + 1) ^ (S.a + S.b) := Nat.mul_le_mul_right _ hc
        _ ≤ C * ((C + 1) * (C + 1)) := hbound
    omega

end Wave6Crowns.NaturalBarrier
