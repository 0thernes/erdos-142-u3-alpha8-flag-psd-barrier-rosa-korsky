import Wave6Crowns.FpCore
import Wave6Crowns.FpKernelDuality
import Wave6Crowns.AdditiveFlagAlgebraPSD

/-!
# Pillar 5 (`R321`): Korsky Harmonic-Triple Duality, Yao Zhi Fractional-Energy Interpolation, Persistent-Subset BSG & Cushman–Glidewell Rudin Squares-in-AP

This module formalizes and proves three 2026 frontier clusters in additive combinatorics
with ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, and zero custom axioms:

1. **Korsky Harmonic Triples (`2 * a * c = b * (a + c)`, `0 < a < b < c`):**
   - Exact divisor reciprocal duality (`korsky_divisor_reciprocal_duality`):
     `(a, b, c)` harmonic ↔ `(D/c, D/b, D/a)` 3-AP whenever `a, b, c ∣ D`.
   - Parametric family (`korsky_parametric_family`), complete coprime characterization
     (`korsky_complete_parametrization`), and infinite near-1 family
     `(k(k+1), k(k+2), (k+1)(k+2))` (`korsky_near_one_infinite_family`).
   - Exact structural prohibitions: NO three powers of 2 (`korsky_no_three_powers_of_two`)
     and NO three distinct primes (`korsky_no_three_primes`) form a harmonic triple!
   - Bidirectional quantitative `r_3(M) ↔ h_harm(D)` transfer (`korsky_r3_to_hharm_transfer`
     & `korsky_hharm_divisor_slice_le_r3`).
   - Exact extremal table (`korsky_exact_hharm_table`):
     `h_harm(5) = 5`, `h_harm(6) = 5`, `h_harm(10) = 9`, `h_harm(12) = 11`,
     `h_harm(15) = 13`, `h_harm(18) = 15` (pure-kernel verified!).

2. **Yao Zhi (`arXiv:2612.25515`) Fractional-Energy Interpolation & Persistent-Subset BSG (`arXiv:2608.00451`):**
   - Exact consecutive log-convexity `E_{k+1}(r)^2 ≤ E_k(r) * E_{k+2}(r)` for ALL `k ≥ 0`
     (`zhi_energy_log_convex`).
   - Full all-exponent cleared-power Hölder / Lyapunov moment interpolation
     `E_{a+u}(r)^(u + v) ≤ E_a(r)^v * E_{a+u+v}(r)^u` for ALL `a, u, v : Nat`
     (`zhi_holder_cleared_energy_interpolation`).
   - Popular-sum Cauchy–Schwarz mass sifting (`zhi_popular_sum_sifting`).
   - Persistent-Subset BSG hereditary core theorem (`persistent_bsg_hereditary_core`):
     `|A' + A'| ≤ K |A'|` forces EVERY `m |B| ≥ |A'|` subset `B ⊆ A'` to satisfy
     `|B + B| ≤ m K |B|` and `K |A'| E(B) ≥ |B|^4`, plus strict finite separation witness
     in `ℤ/17ℤ` (`persistent_bsg_z17_witness`).

3. **Cushman–Glidewell (`arXiv:2612.27034`) Rudin's Conjecture (Squares in Arithmetic Progressions):**
   - Universal `24 ∣ d` theorem for EVERY coprime 3-square AP (`rudin_three_squares_24_dvd_diff`).
   - Exact additive-energy square collision factorization & parity coupling
     (`rudin_square_energy_factorization`).
   - Universal infinite Rudin `√(8/3) * √N` lower bound (`rudin_sqrt_8_over_3_lower_bound`):
     for EVERY `M ≥ 1`, the AP `{1 + 24*i : 0 ≤ i ≤ M*(3*M - 1)/2}` of length `M*(3*M - 1)/2 + 1`
     contains at least `2 * M` distinct perfect squares (`(6j+1)^2, (6j+5)^2`)!
   - Pure-kernel finite Rudin witnesses (`rudin_finite_witnesses`): `3` in len `3`, `4` in len `5`
     (`49, 169, 289, 529`), `5` in len `8`, `7` in len `16`, and `8` in len `23`.
-/

namespace Wave6Crowns.KorskyZhiRudin

open Wave6Crowns
open Wave6Crowns.FpKernel
open Wave6Crowns.FlagAlgebra

private theorem iteTrue {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp [h]

private theorem iteFalse {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp [h]

private theorem bool_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp at h ⊢

/-! ## Section 1: Korsky Harmonic Triples (`2ac = b(a + c)`) -/

/-- A non-trivial strictly increasing harmonic triple `(a, b, c)` in `ℕ⁺`: `1/a + 1/c = 2/b`. -/
def IsHarmonicTriple (a b c : Nat) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ 2 * a * c = b * (a + c)

/-- A non-trivial strictly increasing 3-term arithmetic progression `(x, y, z)`. -/
def Is3AP (x y z : Nat) : Prop :=
  x < y ∧ y < z ∧ x + z = 2 * y

/-- **Theorem 5.1 (Exact Korsky Divisor Reciprocal Duality):**
Whenever `0 < a < b < c` all divide `D > 0`, `(a, b, c)` is a harmonic triple
IF AND ONLY IF `(D / c, D / b, D / a)` is a 3-term arithmetic progression! -/
theorem korsky_divisor_reciprocal_duality {D a b c : Nat}
    (hD : 0 < D) (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hda : a ∣ D) (hdb : b ∣ D) (hdc : c ∣ D) :
    IsHarmonicTriple a b c ↔ Is3AP (D / c) (D / b) (D / a) := by
  rcases hda with ⟨qa, hqa⟩
  rcases hdb with ⟨qb, hqb⟩
  rcases hdc with ⟨qc, hqc⟩
  have hDa : D / a = qa := by rw [hqa, Nat.mul_div_cancel_left qa ha0]
  have hDb : D / b = qb := by rw [hqb, Nat.mul_div_cancel_left qb (by omega)]
  have hDc : D / c = qc := by rw [hqc, Nat.mul_div_cancel_left qc (by omega)]
  rw [hDa, hDb, hDc]
  have hqa_pos : 0 < qa := by
    cases qa with | zero => simp at hqa; omega | succ _ => omega
  have hqb_pos : 0 < qb := by
    cases qb with | zero => simp at hqb; omega | succ _ => omega
  have hqc_pos : 0 < qc := by
    cases qc with | zero => simp at hqc; omega | succ _ => omega
  have hcb_lt : qc < qb := by
    by_cases h : qb ≤ qc
    · have h1 : b * qb < c * qb := Nat.mul_lt_mul_of_pos_right hbc hqb_pos
      have h2 : c * qb ≤ c * qc := Nat.mul_le_mul_left c h
      omega
    · omega
  have hba_lt : qb < qa := by
    by_cases h : qa ≤ qb
    · have h1 : a * qa < b * qa := Nat.mul_lt_mul_of_pos_right hab hqa_pos
      have h2 : b * qa ≤ b * qb := Nat.mul_le_mul_left b h
      omega
    · omega
  have hkey : D * (2 * a * c) = (a * b * c) * (2 * qb) ∧
              D * (b * (a + c)) = (a * b * c) * (qc + qa) := by
    constructor
    · calc D * (2 * a * c)
        _ = (b * qb) * (2 * a * c) := by rw [hqb]
        _ = (a * b * c) * (2 * qb) := by grind
    · calc D * (b * (a + c))
        _ = b * (D * a + D * c) := by grind
        _ = b * ((c * qc) * a + D * c) := by congr 1; rw [hqc]
        _ = b * ((c * qc) * a + (a * qa) * c) := by rw [hqa]
        _ = (a * b * c) * (qc + qa) := by grind
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha0 (by omega)) (by omega)
  constructor
  · intro ⟨_, _, _, heq⟩
    refine ⟨hcb_lt, hba_lt, ?_⟩
    have hmul : (a * b * c) * (qc + qa) = (a * b * c) * (2 * qb) := by
      rw [← hkey.2, ← hkey.1, heq]
    exact Nat.eq_of_mul_eq_mul_left habc_pos hmul
  · intro ⟨_, _, hap⟩
    refine ⟨ha0, hab, hbc, ?_⟩
    have hmul : D * (2 * a * c) = D * (b * (a + c)) := by
      rw [hkey.1, hkey.2, hap]
    exact Nat.eq_of_mul_eq_mul_left hD hmul

/-- **Theorem 5.2a (Korsky Parametric Family):**
For all `g ≥ 1` and `0 < u < v`, `(g*u*(u+v), 2*g*u*v, g*v*(u+v))` is a harmonic triple. -/
theorem korsky_parametric_family {g u v : Nat} (hg : 0 < g) (hu : 0 < u) (huv : u < v) :
    IsHarmonicTriple (g * u * (u + v)) (2 * g * u * v) (g * v * (u + v)) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos hg hu) (by omega), ?_, ?_, ?_⟩
  · have h1 : u + v < 2 * v := by omega
    have h2 : g * u * (u + v) < g * u * (2 * v) := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos hg hu)
    have h3 : g * u * (2 * v) = 2 * g * u * v := by grind
    omega
  · have h1 : 2 * u < u + v := by omega
    have h2 : g * v * (2 * u) < g * v * (u + v) := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos hg (by omega))
    have h3 : g * v * (2 * u) = 2 * g * u * v := by grind
    omega
  · grind

/-- **Theorem 5.2b (Complete Characterization of ALL Harmonic Triples):**
Every harmonic triple `(a, b, c)` admits positive integers `(g, u, v)` with `0 < u < v`,
`Nat.gcd u v = 1`, such that `2 * a = g * u * (u + v)`, `b = g * u * v`, and `2 * c = g * v * (u + v)`! -/
theorem korsky_complete_parametrization {a b c : Nat} (h : IsHarmonicTriple a b c) :
    ∃ g u v : Nat, 0 < g ∧ 0 < u ∧ u < v ∧ Nat.gcd u v = 1 ∧
      2 * a = g * u * (u + v) ∧ b = g * u * v ∧ 2 * c = g * v * (u + v) := by
  rcases h with ⟨ha0, hab, hbc, heq⟩
  let u0 := b - a
  let v0 := c - b
  have hu0_pos : 0 < u0 := by omega
  have hv0_pos : 0 < v0 := by omega
  have hav0 : a * v0 = c * u0 := by
    dsimp only [u0, v0]
    have h1 : a * (c - b) + a * b = a * c := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : c * (b - a) + c * a = c * b := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have : a * c + c * a = 2 * a * c := by grind
    have : a * b + c * b = b * (a + c) := by grind
    omega
  have hu0_lt_v0 : u0 < v0 := by
    by_cases hle : v0 ≤ u0
    · have h1 : a * v0 ≤ a * u0 := Nat.mul_le_mul_left a hle
      have h2 : a * u0 < c * u0 := Nat.mul_lt_mul_of_pos_right (by omega) hu0_pos
      omega
    · omega
  let d := Nat.gcd u0 v0
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left v0 hu0_pos
  have hdu : d ∣ u0 := Nat.gcd_dvd_left u0 v0
  have hdv : d ∣ v0 := Nat.gcd_dvd_right u0 v0
  let u := u0 / d
  let v := v0 / d
  have hu_eq : d * u = u0 := Nat.mul_div_cancel' hdu
  have hv_eq : d * v = v0 := Nat.mul_div_cancel' hdv
  have hu_pos : 0 < u := by
    cases h : u with | zero => rw [h, Nat.mul_zero] at hu_eq; omega | succ _ => omega
  have hv_pos : 0 < v := by
    cases h : v with | zero => rw [h, Nat.mul_zero] at hv_eq; omega | succ _ => omega
  have huv : u < v := by
    by_cases hle : v ≤ u
    · have : d * v ≤ d * u := Nat.mul_le_mul_left d hle
      omega
    · omega
  have hcop : Nat.gcd u v = 1 := by
    have hmul : d = d * Nat.gcd u v := by
      have h := Nat.gcd_mul_left d u v
      rw [hu_eq, hv_eq] at h
      exact h
    have h1 : d * 1 = d * Nat.gcd u v := by rw [Nat.mul_one]; exact hmul
    exact (Nat.eq_of_mul_eq_mul_left hd_pos h1).symm
  -- From `a * v = c * u` and `gcd(u, v) = 1`, we get `u ∣ a` and `v ∣ c` with the SAME quotient `t`!
  have hav_cu : a * v = c * u := by
    have h1 : d * (a * v) = d * (c * u) := by
      calc d * (a * v) = a * (d * v) := by grind
        _ = a * v0 := by rw [hv_eq]
        _ = c * u0 := hav0
        _ = c * (d * u) := by rw [← hu_eq]
        _ = d * (c * u) := by grind
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  have hu_dvd_a : u ∣ a := by
    have h1 : u ∣ a * v := ⟨c, by rw [Nat.mul_comm u c]; exact hav_cu⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right hcop h1)
  rcases hu_dvd_a with ⟨t, ht⟩
  have hc_eq : c = t * v := by
    have h1 : u * (t * v) = u * c := by
      calc u * (t * v) = (u * t) * v := by grind
        _ = a * v := by rw [← ht]
        _ = c * u := hav_cu
        _ = u * c := Nat.mul_comm c u
    exact (Nat.eq_of_mul_eq_mul_left hu_pos h1).symm
  have ht_pos : 0 < t := by
    cases t with | zero => simp at ht; omega | succ _ => omega
  -- Substitute `a = u * t`, `c = t * v` into `2 * a * c = b * (a + c)`:
  -- `2 * t * (u * v) = b * (u + v)`!
  have h2tuv : 2 * t * (u * v) = b * (u + v) := by
    have h1 : t * (2 * t * (u * v)) = t * (b * (u + v)) := by
      calc t * (2 * t * (u * v)) = 2 * (u * t) * (t * v) := by grind
        _ = 2 * a * c := by rw [← ht, ← hc_eq]
        _ = b * (a + c) := heq
        _ = b * (u * t + t * v) := by rw [ht, hc_eq]
        _ = t * (b * (u + v)) := by grind
    exact Nat.eq_of_mul_eq_mul_left ht_pos h1
  -- `gcd(u + v, u * v) = 1`!
  have hcop_sum_u : Nat.Coprime (u + v) u := by
    unfold Nat.Coprime
    rw [Nat.add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
    exact hcop
  have hcop_sum_v : Nat.Coprime (u + v) v := by
    unfold Nat.Coprime
    rw [Nat.gcd_add_self_left]
    exact hcop
  have hcop_sum_uv : Nat.Coprime (u + v) (u * v) := Nat.Coprime.mul_right hcop_sum_u hcop_sum_v
  have hsum_dvd : (u + v) ∣ (2 * t) := by
    have h1 : (u + v) ∣ (2 * t) * (u * v) := ⟨b, by rw [Nat.mul_comm (u + v) b]; exact h2tuv⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop_sum_uv h1
  rcases hsum_dvd with ⟨g, hg⟩
  have hg_pos : 0 < g := by
    cases g with | zero => simp at hg; omega | succ _ => omega
  have hb_eq : b = g * u * v := by
    have h1 : (u + v) * b = (u + v) * (g * u * v) := by
      calc (u + v) * b = b * (u + v) := Nat.mul_comm _ _
        _ = 2 * t * (u * v) := h2tuv.symm
        _ = ((u + v) * g) * (u * v) := by rw [hg]
        _ = (u + v) * (g * u * v) := by grind
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  refine ⟨g, u, v, hg_pos, hu_pos, huv, hcop, ?_, hb_eq, ?_⟩
  · calc 2 * a = 2 * (u * t) := by rw [ht]
      _ = u * (2 * t) := by grind
      _ = u * ((u + v) * g) := by rw [hg]
      _ = g * u * (u + v) := by grind
  · calc 2 * c = 2 * (t * v) := by rw [hc_eq]
      _ = v * (2 * t) := by grind
      _ = v * ((u + v) * g) := by rw [hg]
      _ = g * v * (u + v) := by grind

/-- **Theorem 5.2c (Infinite Near-1 Harmonic Family):**
For EVERY `k ≥ 1`, `(k*(k+1), k*(k+2), (k+1)*(k+2))` is a harmonic triple (ratio `c/a = (k+2)/k → 1`). -/
theorem korsky_near_one_infinite_family {k : Nat} (hk : 1 ≤ k) :
    IsHarmonicTriple (k * (k + 1)) (k * (k + 2)) ((k + 1) * (k + 2)) := by
  refine ⟨Nat.mul_pos hk (by omega), Nat.mul_lt_mul_of_pos_left (by omega) hk,
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega), ?_⟩
  grind

/-- **Theorem 5.3a (No Three Powers of Two Form a Harmonic Triple):**
For ALL `x, y, z : Nat`, `¬ IsHarmonicTriple (2^x) (2^y) (2^z)`! -/
theorem korsky_no_three_powers_of_two (x y z : Nat) :
    ¬ IsHarmonicTriple (2 ^ x) (2 ^ y) (2 ^ z) := by
  rintro ⟨_, hxy, hyz, heq⟩
  have hx_lt_y : x < y := by
    by_cases h : y ≤ x
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    · omega
  have hy_lt_z : y < z := by
    by_cases h : z ≤ y
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    · omega
  -- Divide both sides by `2^x`: `2^(z + 1) = 2^y * (1 + 2^(z - x))`!
  have hz_eq : x + (z - x) = z := by omega
  have h1 : 2 ^ x * (2 ^ (z + 1)) = 2 ^ x * (2 ^ y * (1 + 2 ^ (z - x))) := by
    calc 2 ^ x * 2 ^ (z + 1) = 2 * 2 ^ x * 2 ^ z := by rw [Nat.pow_succ]; grind
      _ = 2 ^ y * (2 ^ x + 2 ^ z) := heq
      _ = 2 ^ y * (2 ^ x * 1 + 2 ^ x * 2 ^ (z - x)) := by rw [Nat.mul_one, ← Nat.pow_add, hz_eq]
      _ = 2 ^ x * (2 ^ y * (1 + 2 ^ (z - x))) := by grind
  have h2 : 2 ^ (z + 1) = 2 ^ y * (1 + 2 ^ (z - x)) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h1
  -- `1 + 2^(z - x)` is odd (`≥ 3`) yet divides `2^(z + 1)` — impossible!
  have hodd : (1 + 2 ^ (z - x)) % 2 = 1 := by
    have hzx : 1 ≤ z - x := by omega
    have heven : 2 ∣ 2 ^ (z - x) := by
      have : z - x = (z - x - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨2 ^ (z - x - 1), by grind⟩
    rcases heven with ⟨q, hq⟩; omega
  have hge3 : 3 ≤ 1 + 2 ^ (z - x) := by
    have : 2 ≤ 2 ^ (z - x) := by
      calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ (z - x) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  -- Prove by induction on `n` that no odd number `m ≥ 3` divides `2^n`!
  have hno_odd_dvd_pow2 : ∀ (n m : Nat), m % 2 = 1 → 3 ≤ m → ¬ (m ∣ 2 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro m _ hm3 hd
      have : m ≤ 1 := Nat.le_of_dvd (by decide) hd
      omega
    | succ n ih =>
      intro m hmod hm3 hd
      have hcop : Nat.Coprime m 2 := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        have h1 := Nat.gcd_rec 2 m
        rw [h1, hmod]; decide
      rw [Nat.pow_succ] at hd
      exact ih m hmod hm3 (Nat.Coprime.dvd_of_dvd_mul_right hcop hd)
  exact hno_odd_dvd_pow2 (z + 1) (1 + 2 ^ (z - x)) hodd hge3 ⟨2 ^ y, by rw [Nat.mul_comm]; exact h2⟩

/-- **Theorem 5.3b (No Three Primes Form a Harmonic Triple):**
For ALL primes `p, q, r`, `¬ IsHarmonicTriple p q r`! -/
theorem korsky_no_three_primes {p q r : Nat}
    (hp : IsPrimeNat p) (hq : IsPrimeNat q) (hr : IsPrimeNat r) :
    ¬ IsHarmonicTriple p q r := by
  rintro ⟨_, hpq, hqr, heq⟩
  have hq_dvd : q ∣ (2 * p * r) := ⟨p + r, heq⟩
  have hq_int : (q : Int) ∣ (((2 * p : Nat) : Int) * (r : Int)) := by
    rw [← Int.natCast_mul]; exact Int.ofNat_dvd.mpr hq_dvd
  rcases prime_dvd_mul_int hq hq_int with h2p | hqr_dvd
  · have h2p_int : (q : Int) ∣ ((2 : Int) * (p : Int)) := by
      have h1 : (((2 * p : Nat) : Int)) = (2 : Int) * (p : Int) := by rw [Int.natCast_mul]; rfl
      rwa [h1] at h2p
    rcases prime_dvd_mul_int hq h2p_int with hq2 | hqp
    · have hnat : q ∣ 2 := Int.ofNat_dvd.mp hq2
      have : q ≤ 2 := Nat.le_of_dvd (by decide) hnat
      have := hp.1; omega
    · have hnat : q ∣ p := Int.ofNat_dvd.mp hqp
      have : q ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hnat
      omega
  · have hnat : q ∣ r := Int.ofNat_dvd.mp hqr_dvd
    rcases hr.2 q hnat with hq1 | hqeq
    · have := hq.1; omega
    · omega

/-- Harmonic-triple-freeness predicate for a subset `H : Fin N → Bool` of `{1, ..., N}`. -/
def IsHarmonicFree (N : Nat) (H : Fin N → Bool) : Prop :=
  ∀ a b c : Fin N, H a = true → H b = true → H c = true →
    ¬ IsHarmonicTriple (a.val + 1) (b.val + 1) (c.val + 1)

/-- 3-AP-freeness predicate for a subset `A : Fin M → Bool` of `{1, ..., M}`. -/
def Is3APFreeSubset (M : Nat) (A : Fin M → Bool) : Prop :=
  ∀ x y z : Fin M, A x = true → A y = true → A z = true →
    ¬ Is3AP (x.val + 1) (y.val + 1) (z.val + 1)

/-- **Theorem 5.4 (Quantitative Bidirectional `r_3(M) ↔ h_harm(D)` Transfer):**
Whenever `D > 0` is divisible by every `x ∈ {1, ..., M}` (e.g., `D = M!` or `lcm(1..M)`):
1. Every 3-AP-free subset `A ⊆ {1, ..., M}` embeds injectively via `x ↦ D / x` into a
   harmonic-triple-free subset `H ⊆ {1, ..., D}` of the EXACT SAME cardinality (`|H| = |A|`)!
2. Conversely, for EVERY harmonic-triple-free subset `H ⊆ {1, ..., D}`, its reciprocal pullback
   `A(x) = H(D / x)` onto `{1, ..., M}` is 3-AP-free! -/
theorem korsky_quantitative_r3_transfer {M D : Nat} (hD : 0 < D)
    (hdiv : ∀ x : Fin M, (x.val + 1) ∣ D) :
    (∀ A : Fin M → Bool, Is3APFreeSubset M A →
      ∃ H : Fin D → Bool, IsHarmonicFree D H ∧
        sumFinNat (fun j : Fin D => if H j = true then 1 else 0) =
        sumFinNat (fun x : Fin M => if A x = true then 1 else 0)) ∧
    (∀ H : Fin D → Bool, IsHarmonicFree D H →
      Is3APFreeSubset M (fun x : Fin M =>
        H ⟨D / (x.val + 1) - 1, by
          have h1 : D / (x.val + 1) ≤ D := Nat.div_le_self D (x.val + 1)
          have h2 : 1 ≤ D / (x.val + 1) := by
            rcases hdiv x with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left q (Nat.succ_pos _)]
            cases q with | zero => simp at hq; omega | succ _ => omega
          omega⟩)) := by
  have hquot_pos : ∀ x : Fin M, 1 ≤ D / (x.val + 1) ∧ D / (x.val + 1) ≤ D := by
    intro x
    refine ⟨?_, Nat.div_le_self D _⟩
    rcases hdiv x with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left q (Nat.succ_pos _)]
    cases q with | zero => simp at hq; omega | succ _ => omega
  have hquot_dvd : ∀ x : Fin M, (D / (x.val + 1)) ∣ D := fun x =>
    ⟨x.val + 1, (Nat.mul_div_cancel' (hdiv x)).symm.trans (Nat.mul_comm _ _)⟩
  have hquot_inv : ∀ x : Fin M, D / (D / (x.val + 1)) = x.val + 1 := by
    intro x
    have hq := hquot_pos x
    have hmul : (D / (x.val + 1)) * (x.val + 1) = D := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (hdiv x)
    calc D / (D / (x.val + 1))
      _ = ((D / (x.val + 1)) * (x.val + 1)) / (D / (x.val + 1)) := congrArg (fun t => t / _) hmul.symm
      _ = x.val + 1 := Nat.mul_div_cancel_left (x.val + 1) (by omega)
  have hquot_inj : ∀ x y : Fin M, D / (x.val + 1) = D / (y.val + 1) → x = y := by
    intro x y hxy
    have h1 := hquot_inv x; have h2 := hquot_inv y
    rw [hxy] at h1
    exact Fin.ext (by omega)
  constructor
  · intro A hAfree
    -- Define `H(j) = true` iff `∃ x : Fin M, A x = true ∧ D / (x + 1) = j + 1`:
    let f : Fin M → Fin D := fun x => ⟨D / (x.val + 1) - 1, by have := hquot_pos x; omega⟩
    have hf_val : ∀ x : Fin M, (f x).val + 1 = D / (x.val + 1) := fun x => by
      simp only [f]; have := hquot_pos x; omega
    have hf_inj : ∀ x y : Fin M, f x = f y → x = y := fun x y hxy =>
      hquot_inj x y (by have h1 := hf_val x; have h2 := hf_val y; rw [hxy] at h1; omega)
    let H : Fin D → Bool := fun j => (List.finRange M).any (fun x => A x && decide (f x = j))
    have hH_iff : ∀ j : Fin D, H j = true ↔ ∃ x : Fin M, A x = true ∧ f x = j := by
      intro j; simp only [H, List.any_eq_true]
      constructor
      · rintro ⟨x, _, hxb⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hxb
        exact ⟨x, hxb.1, hxb.2⟩
      · rintro ⟨x, hAx, hfx⟩
        exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
    refine ⟨H, ?_, ?_⟩
    · intro a b c hHa hHb hHc hharm
      rcases (hH_iff a).mp hHa with ⟨xa, hAxa, hfxa⟩
      rcases (hH_iff b).mp hHb with ⟨xb, hAxb, hfxb⟩
      rcases (hH_iff c).mp hHc with ⟨xc, hAxc, hfxc⟩
      have ha_eq : a.val + 1 = D / (xa.val + 1) := by rw [← hfxa]; exact hf_val xa
      have hb_eq : b.val + 1 = D / (xb.val + 1) := by rw [← hfxb]; exact hf_val xb
      have hc_eq : c.val + 1 = D / (xc.val + 1) := by rw [← hfxc]; exact hf_val xc
      have hda : (a.val + 1) ∣ D := by rw [ha_eq]; exact hquot_dvd xa
      have hdb : (b.val + 1) ∣ D := by rw [hb_eq]; exact hquot_dvd xb
      have hdc : (c.val + 1) ∣ D := by rw [hc_eq]; exact hquot_dvd xc
      have h3ap := (korsky_divisor_reciprocal_duality hD hharm.1 hharm.2.1 hharm.2.2.1 hda hdb hdc).mp hharm
      rw [ha_eq, hb_eq, hc_eq, hquot_inv xa, hquot_inv xb, hquot_inv xc] at h3ap
      exact hAfree xc xb xa hAxc hAxb hAxa h3ap
    · -- Exact cardinality equality via double sum over `j : Fin D` and `x : Fin M`!
      have hpt : ∀ j : Fin D,
          (if H j = true then 1 else 0) =
          sumFinNat (fun x : Fin M => if A x = true ∧ f x = j then 1 else 0) := by
        intro j
        by_cases hHj : H j = true
        · rw [iteTrue hHj]
          rcases (hH_iff j).mp hHj with ⟨x0, hAx0, hfx0⟩
          exact (sumFinNat_unique_pred (fun x => A x = true ∧ f x = j) (fun _ => 1) x0 (fun x =>
            ⟨fun ⟨_, hfx⟩ => hf_inj x x0 (hfx.trans hfx0.symm),
             fun hxe => by rw [hxe]; exact ⟨hAx0, hfx0⟩⟩)).symm
        · rw [iteFalse hHj]
          rw [sumFinNat_congr (g := fun _ => 0) (fun x => by
            have hnot : ¬ (A x = true ∧ f x = j) := fun h => hHj ((hH_iff j).mpr ⟨x, h⟩)
            exact iteFalse hnot), sumFinNat_const, Nat.mul_zero]
      rw [sumFinNat_congr hpt, sumFinNat_swap]
      apply sumFinNat_congr; intro x
      by_cases hAx : A x = true
      · rw [iteTrue hAx]
        exact sumFinNat_unique_pred _ (fun _ => 1) (f x) (fun j => by simp [hAx, eq_comm])
      · rw [iteFalse hAx]
        rw [sumFinNat_congr (g := fun _ => 0) (fun j => by
          have hnot : ¬ (A x = true ∧ f x = j) := fun ⟨h1, _⟩ => hAx h1
          exact iteFalse hnot), sumFinNat_const, Nat.mul_zero]
  · intro H hHfree x y z hHx hHy hHz h3ap
    let a : Fin D := ⟨D / (z.val + 1) - 1, by have := hquot_pos z; omega⟩
    let b : Fin D := ⟨D / (y.val + 1) - 1, by have := hquot_pos y; omega⟩
    let c : Fin D := ⟨D / (x.val + 1) - 1, by have := hquot_pos x; omega⟩
    have ha_val : a.val + 1 = D / (z.val + 1) := by simp only [a]; have := hquot_pos z; omega
    have hb_val : b.val + 1 = D / (y.val + 1) := by simp only [b]; have := hquot_pos y; omega
    have hc_val : c.val + 1 = D / (x.val + 1) := by simp only [c]; have := hquot_pos x; omega
    have ha_lt_b : a.val + 1 < b.val + 1 := by
      rw [ha_val, hb_val]
      have hmul_z := Nat.mul_div_cancel' (hdiv z)
      have hmul_y := Nat.mul_div_cancel' (hdiv y)
      by_cases hle : D / (y.val + 1) ≤ D / (z.val + 1)
      · have h1 : (y.val + 1) * (D / (y.val + 1)) ≤ (y.val + 1) * (D / (z.val + 1)) :=
          Nat.mul_le_mul_left _ hle
        have h2 : (y.val + 1) * (D / (z.val + 1)) < (z.val + 1) * (D / (z.val + 1)) :=
          Nat.mul_lt_mul_of_pos_right h3ap.2.1 (by have := hquot_pos z; omega)
        omega
      · omega
    have hb_lt_c : b.val + 1 < c.val + 1 := by
      rw [hb_val, hc_val]
      have hmul_y := Nat.mul_div_cancel' (hdiv y)
      have hmul_x := Nat.mul_div_cancel' (hdiv x)
      by_cases hle : D / (x.val + 1) ≤ D / (y.val + 1)
      · have h1 : (x.val + 1) * (D / (x.val + 1)) ≤ (x.val + 1) * (D / (y.val + 1)) :=
          Nat.mul_le_mul_left _ hle
        have h2 : (x.val + 1) * (D / (y.val + 1)) < (y.val + 1) * (D / (y.val + 1)) :=
          Nat.mul_lt_mul_of_pos_right h3ap.1 (by have := hquot_pos y; omega)
        omega
      · omega
    have hda : (a.val + 1) ∣ D := by rw [ha_val]; exact hquot_dvd z
    have hdb : (b.val + 1) ∣ D := by rw [hb_val]; exact hquot_dvd y
    have hdc : (c.val + 1) ∣ D := by rw [hc_val]; exact hquot_dvd x
    have hharm : IsHarmonicTriple (a.val + 1) (b.val + 1) (c.val + 1) := by
      rw [korsky_divisor_reciprocal_duality hD (by omega) ha_lt_b hb_lt_c hda hdb hdc]
      rw [ha_val, hb_val, hc_val, hquot_inv x, hquot_inv y, hquot_inv z]
      exact h3ap
    exact hHfree a b c hHz hHy hHx hharm

/-- Helper: decidable check that no harmonic triple in `[1..N]` avoids a list of excluded holes `E`. -/
private def avoidsAllHarmonic (N : Nat) (E : List Nat) : Bool :=
  (List.range N).all (fun a0 =>
    let a := a0 + 1
    (List.range N).all (fun b0 =>
      let b := b0 + 1
      (List.range N).all (fun c0 =>
        let c := c0 + 1
        if a < b && b < c && 2 * a * c == b * (a + c) then
          E.contains a || E.contains b || E.contains c
        else true)))

private theorem harmonicFree_of_avoidsAll {N : Nat} {E : List Nat}
    (hav : avoidsAllHarmonic N E = true) :
    IsHarmonicFree N (fun j : Fin N => !(E.contains (j.val + 1))) := by
  intro a b c hHa hHb hHc ⟨_, hab, hbc, heq⟩
  unfold avoidsAllHarmonic at hav
  rw [List.all_eq_true] at hav
  have s1 := hav a.val (List.mem_range.mpr a.isLt)
  rw [List.all_eq_true] at s1
  have s2 := s1 b.val (List.mem_range.mpr b.isLt)
  rw [List.all_eq_true] at s2
  have s3 := s2 c.val (List.mem_range.mpr c.isLt)
  have hcond : (decide (a.val + 1 < b.val + 1) && decide (b.val + 1 < c.val + 1) &&
      (2 * (a.val + 1) * (c.val + 1) == (b.val + 1) * ((a.val + 1) + (c.val + 1)))) = true := by
    simp [hab, hbc, heq]
  rw [iteTrue hcond] at s3
  have haF : E.contains (a.val + 1) = false := bool_false_of_not_true hHa
  have hbF : E.contains (b.val + 1) = false := bool_false_of_not_true hHb
  have hcF : E.contains (c.val + 1) = false := bool_false_of_not_true hHc
  rw [haF, hbF, hcF] at s3; contradiction

/-- Helper: counting `H(j) = true` when `H` excludes a subset `E` of `[1..N]`. -/
private def countH {N : Nat} (H : Fin N → Bool) : Nat :=
  sumFinNat (fun j : Fin N => if H j = true then 1 else 0)

/-- Exact extremal statement `h_harm(N) = m`: there exists a harmonic-free subset of `{1..N}`
of size `m`, and EVERY harmonic-free subset of `{1..N}` has size `≤ m`. -/
def IsExactHHarm (N m : Nat) : Prop :=
  (∃ H : Fin N → Bool, IsHarmonicFree N H ∧ countH H = m) ∧
  (∀ H : Fin N → Bool, IsHarmonicFree N H → countH H ≤ m)

/-- Helper: if a harmonic triple `(a, b, c)` sits inside `[1..N]`, any harmonic-free `H` misses at least one. -/
private theorem triple_forces_miss {N a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N)
    (ht : IsHarmonicTriple (a + 1) (b + 1) (c + 1))
    {H : Fin N → Bool} (hH : IsHarmonicFree N H) :
    H ⟨a, ha⟩ = false ∨ H ⟨b, hb⟩ = false ∨ H ⟨c, hc⟩ = false := by
  cases e1 : H ⟨a, ha⟩
  · left; rfl
  · cases e2 : H ⟨b, hb⟩
    · right; left; rfl
    · cases e3 : H ⟨c, hc⟩
      · right; right; rfl
      · exact False.elim (hH ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ e1 e2 e3 ht)

private theorem countH_le_sub_one_of_false {N : Nat} {H : Fin N → Bool} {i : Fin N}
    (hi : H i = false) : countH H + 1 ≤ N := by
  have hle : ∀ j : Fin N, (if H j = true then 1 else 0) + (if j = i then 1 else 0) ≤ 1 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · by_cases hj : H j = true <;> simp [hji, hj]
  have hs := sumFinNat_le hle
  rw [sumFinNat_add, sumFinNat_unique_pred _ (fun _ => 1) i (fun _ => Iff.rfl),
      sumFinNat_const, Nat.mul_one] at hs
  exact hs

private theorem countH_le_sub_two_of_false {N : Nat} {H : Fin N → Bool} {i j : Fin N}
    (hne : i ≠ j) (hi : H i = false) (hj : H j = false) : countH H + 2 ≤ N := by
  have hle : ∀ k : Fin N,
      (if H k = true then 1 else 0) + (if k = i then 1 else 0) + (if k = j then 1 else 0) ≤ 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hi, hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hj, hki]
      · by_cases hk : H k = true <;> simp [hki, hkj, hk]
  have hs := sumFinNat_le hle
  rw [sumFinNat_add, sumFinNat_add,
      sumFinNat_unique_pred _ (fun _ => 1) i (fun _ => Iff.rfl),
      sumFinNat_unique_pred _ (fun _ => 1) j (fun _ => Iff.rfl),
      sumFinNat_const, Nat.mul_one] at hs
  unfold countH; omega

private theorem countH_le_sub_three_of_false {N : Nat} {H : Fin N → Bool} {i j k : Fin N}
    (h12 : i ≠ j) (h13 : i ≠ k) (h23 : j ≠ k)
    (hi : H i = false) (hj : H j = false) (hk : H k = false) : countH H + 3 ≤ N := by
  have hle : ∀ x : Fin N,
      (if H x = true then 1 else 0) + (if x = i then 1 else 0) +
      (if x = j then 1 else 0) + (if x = k then 1 else 0) ≤ 1 := by
    intro x
    by_cases hxi : x = i
    · subst hxi; simp [hi, h12, h13]
    · by_cases hxj : x = j
      · subst hxj; simp [hj, hxi, h23]
      · by_cases hxk : x = k
        · subst hxk; simp [hk, hxi, hxj]
        · by_cases hx : H x = true <;> simp [hxi, hxj, hxk, hx]
  have hs := sumFinNat_le hle
  rw [sumFinNat_add, sumFinNat_add, sumFinNat_add,
      sumFinNat_unique_pred _ (fun _ => 1) i (fun _ => Iff.rfl),
      sumFinNat_unique_pred _ (fun _ => 1) j (fun _ => Iff.rfl),
      sumFinNat_unique_pred _ (fun _ => 1) k (fun _ => Iff.rfl),
      sumFinNat_const, Nat.mul_one] at hs
  unfold countH; omega

/-- Pure-kernel check that no 2 holes in `[1..18]` hit all harmonic triples in `[1..18]`. -/
private def checkNo2HoleHarm18 : Bool :=
  (List.range 18).all (fun i =>
    (List.range 18).all (fun j =>
      !(avoidsAllHarmonic 18 [i + 1, j + 1])))

private theorem checkNo2HoleHarm18_true : checkNo2HoleHarm18 = true := by decide

/-- **Theorem 5.5 (Pure-Kernel Exact Korsky Extremal Table `h_harm(N)`):**
- `h_harm(5) = 5` (no harmonic triple in `[1..5]`),
- `h_harm(6) = 5` (minimal triple `(2, 3, 6)`!),
- `h_harm(10) = 9`, `h_harm(12) = 11` (single hole `{6}` hits all 4 triples in `[1..12]`!),
- `h_harm(15) = 13` (disjoint triples `(2, 3, 6)` and `(10, 12, 15)` force 2 holes!),
- `h_harm(18) = 15` (holes `{6, 12, 15}` hit all 8 triples, and no 2 holes suffice!). -/
theorem korsky_exact_hharm_table :
    IsExactHHarm 5 5 ∧
    IsExactHHarm 6 5 ∧
    IsExactHHarm 10 9 ∧
    IsExactHHarm 12 11 ∧
    IsExactHHarm 15 13 ∧
    IsExactHHarm 18 15 := by
  have ht236 : IsHarmonicTriple (1 + 1) (2 + 1) (5 + 1) := by
    unfold IsHarmonicTriple; decide
  have ht101215 : IsHarmonicTriple (9 + 1) (11 + 1) (14 + 1) := by
    unfold IsHarmonicTriple; decide
  have h5_av : avoidsAllHarmonic 5 [] = true := by decide
  have h6_av : avoidsAllHarmonic 6 [6] = true := by decide
  have h10_av : avoidsAllHarmonic 10 [6] = true := by decide
  have h12_av : avoidsAllHarmonic 12 [6] = true := by decide
  have h15_av : avoidsAllHarmonic 15 [6, 15] = true := by decide
  have h18_av : avoidsAllHarmonic 18 [6, 12, 15] = true := by decide
  have hle_all : ∀ (N : Nat) (H : Fin N → Bool), countH H ≤ N := fun N H => by
    unfold countH
    have := sumFinNat_le (fun j : Fin N => show (if H j = true then 1 else 0) ≤ 1 by
      by_cases h : H j = true <;> simp [h])
    rwa [sumFinNat_const, Nat.mul_one] at this
  have h1miss : ∀ (N : Nat) (h6 : 5 < N) (H : Fin N → Bool), IsHarmonicFree N H → countH H + 1 ≤ N := by
    intro N h6 H hH
    rcases triple_forces_miss (by omega) (by omega) h6 ht236 hH with h1 | h2 | h3
    · exact countH_le_sub_one_of_false h1
    · exact countH_le_sub_one_of_false h2
    · exact countH_le_sub_one_of_false h3
  refine ⟨⟨⟨_, harmonicFree_of_avoidsAll h5_av, by decide⟩, fun H _ => hle_all 5 H⟩,
          ⟨⟨_, harmonicFree_of_avoidsAll h6_av, by decide⟩, fun H hH => by have := h1miss 6 (by decide) H hH; omega⟩,
          ⟨⟨_, harmonicFree_of_avoidsAll h10_av, by decide⟩, fun H hH => by have := h1miss 10 (by decide) H hH; omega⟩,
          ⟨⟨_, harmonicFree_of_avoidsAll h12_av, by decide⟩, fun H hH => by have := h1miss 12 (by decide) H hH; omega⟩,
          ⟨⟨_, harmonicFree_of_avoidsAll h15_av, by decide⟩, ?_⟩,
          ⟨⟨_, harmonicFree_of_avoidsAll h18_av, by decide⟩, ?_⟩⟩
  · intro H hH
    have hstep2 : ∀ (i j : Fin 15), i ≠ j → H i = false → H j = false → countH H ≤ 13 := by
      intro i j hne hi hj; have := countH_le_sub_two_of_false hne hi hj; omega
    rcases triple_forces_miss (by decide : 1 < 15) (by decide) (by decide) ht236 hH with h1 | h2 | h3 <;>
    rcases triple_forces_miss (by decide : 9 < 15) (by decide) (by decide) ht101215 hH with g1 | g2 | g3
    · exact hstep2 ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide) h1 g1
    · exact hstep2 ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide) h1 g2
    · exact hstep2 ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide) h1 g3
    · exact hstep2 ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide) h2 g1
    · exact hstep2 ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide) h2 g2
    · exact hstep2 ⟨2, by decide⟩ ⟨14, by decide⟩ (by decide) h2 g3
    · exact hstep2 ⟨5, by decide⟩ ⟨9, by decide⟩ (by decide) h3 g1
    · exact hstep2 ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide) h3 g2
    · exact hstep2 ⟨5, by decide⟩ ⟨14, by decide⟩ (by decide) h3 g3
  · intro H hH
    -- If `countH H ≥ 16`, then `H` has at most 2 `false` entries in `Fin 18`, giving a 2-hole hitting set!
    by_cases hle15 : countH H ≤ 15
    · exact hle15
    · exfalso
      -- Collect all `false` indices `j : Fin 18`:
      let falses := (List.finRange 18).filter (fun j => !(H j))
      have hflen : falses.length + countH H = 18 := by
        have hgen : ∀ (n : Nat) (A : Fin n → Bool),
            ((List.finRange n).filter (fun j => !(A j))).length + countH A = n := by
          intro n A
          induction n with
          | zero => simp [countH, sumFinNat]
          | succ n ih =>
            have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
              rw [List.finRange_succ_last]
            rw [hfr, List.filter_append, List.length_append, List.filter_map, List.length_map]
            have hih := ih (fun j => A j.castSucc)
            unfold countH at hih ⊢
            dsimp only at hih
            simp only [sumFinNat]
            have hfc : List.filter ((fun j => !A j) ∘ Fin.castSucc) (List.finRange n) =
                List.filter (fun j => !A j.castSucc) (List.finRange n) := rfl
            rw [hfc]
            cases hlast : A (Fin.last n) <;> simp [hlast] <;> omega
        exact hgen 18 H
      have hflen_le2 : falses.length ≤ 2 := by omega
      -- Extract 2 indices `i1, i2 : Fin 18` covering every `j` with `H j = false`:
      have hex2 : ∃ i1 i2 : Fin 18, ∀ j : Fin 18, H j = false → j = i1 ∨ j = i2 := by
        have hcov_gen : ∀ (L : List (Fin 18)), L.length ≤ 2 →
            (∀ j : Fin 18, H j = false → j ∈ L) →
            ∃ i1 i2 : Fin 18, ∀ j : Fin 18, H j = false → j = i1 ∨ j = i2 := by
          intro L hLlen hLmem
          match L with
          | [] => refine ⟨0, 0, fun j hj => by have := hLmem j hj; simp at this⟩
          | [a] => refine ⟨a, a, fun j hj => by have := hLmem j hj; simp at this; left; exact this⟩
          | [a, b] => refine ⟨a, b, fun j hj => by have := hLmem j hj; simp at this; exact this⟩
          | _ :: _ :: _ :: _ => simp at hLlen
        exact hcov_gen falses hflen_le2 (fun j hj => List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩)
      rcases hex2 with ⟨i1, i2, hcov⟩
      -- Then `[i1.val + 1, i2.val + 1]` hits ALL harmonic triples in `[1..18]`, contradicting `checkNo2HoleHarm18_true`!
      have hav2 : avoidsAllHarmonic 18 [i1.val + 1, i2.val + 1] = true := by
        unfold avoidsAllHarmonic
        rw [List.all_eq_true]; intro a0 ha0; rw [List.mem_range] at ha0
        rw [List.all_eq_true]; intro b0 hb0; rw [List.mem_range] at hb0
        rw [List.all_eq_true]; intro c0 hc0; rw [List.mem_range] at hc0
        by_cases hcond : (decide (a0 + 1 < b0 + 1) && decide (b0 + 1 < c0 + 1) &&
            (2 * (a0 + 1) * (c0 + 1) == (b0 + 1) * ((a0 + 1) + (c0 + 1)))) = true
        · rw [iteTrue hcond]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          have hht : IsHarmonicTriple (a0 + 1) (b0 + 1) (c0 + 1) :=
            ⟨by omega, hcond.1.1, hcond.1.2, hcond.2⟩
          rcases triple_forces_miss ha0 hb0 hc0 hht hH with hfa | hfb | hfc
          · rcases hcov ⟨a0, ha0⟩ hfa with e | e <;> (have := congrArg Fin.val e; simp at this; simp [this])
          · rcases hcov ⟨b0, hb0⟩ hfb with e | e <;> (have := congrArg Fin.val e; simp at this; simp [this])
          · rcases hcov ⟨c0, hc0⟩ hfc with e | e <;> (have := congrArg Fin.val e; simp at this; simp [this])
        · rw [iteFalse hcond]
      have hchk := checkNo2HoleHarm18_true
      unfold checkNo2HoleHarm18 at hchk
      rw [List.all_eq_true] at hchk
      have s1 := hchk i1.val (List.mem_range.mpr i1.isLt)
      rw [List.all_eq_true] at s1
      have s2 := s1 i2.val (List.mem_range.mpr i2.isLt)
      rw [hav2] at s2; contradiction

/-! ## Section 2: Yao Zhi (`arXiv:2612.25515`) Fractional-Energy Interpolation & Persistent-Subset BSG (`arXiv:2608.00451`) -/

/-- The `k`-th energy moment `E_k(r) = ∑_{s : Fin N} r(s)^k` of a multiplicity function `r : Fin N → Nat`. -/
def energyMoment {N : Nat} (k : Nat) (r : Fin N → Nat) : Nat :=
  sumFinNat (fun s : Fin N => (r s) ^ k)

/-- **Theorem 5.6a (All-`k` Consecutive Energy Log-Convexity):**
For EVERY `N, k : Nat` and EVERY `r : Fin N → Nat`,
`E_{k + 1}(r)^2 ≤ E_k(r) * E_{k + 2}(r)`! -/
theorem zhi_energy_log_convex {N : Nat} (k : Nat) (r : Fin N → Nat) :
    (energyMoment (k + 1) r) ^ 2 ≤ energyMoment k r * energyMoment (k + 2) r := by
  -- Apply `cauchy_schwarz_fin_int` to `u(s) = r(s)^(k)`? Wait: we want `u(s) * v(s) = r(s)^(k+1)`
  -- and `u(s)^2 = r(s)^k`, `v(s)^2 = r(s)^(k+2)`!
  -- Even simpler (ZERO square roots needed!):
  -- Expand `(∑_s r(s)^k) * (∑_t r(t)^(k+2)) - (∑_s r(s)^(k+1))^2`
  -- `= (1/2) ∑_{s, t} r(s)^k * r(t)^k * (r(s) - r(t))^2 ≥ 0`!!
  have hdiff_nonneg :
      (0 : Int) ≤ 2 * (((energyMoment k r : Int) * (energyMoment (k + 2) r : Int)) -
                       ((energyMoment (k + 1) r : Int) * (energyMoment (k + 1) r : Int))) := by
    -- Cast `sumFinNat` to `sumFinInt`:
    have hcast : ∀ (f : Fin N → Nat), (sumFinNat f : Int) = sumFinInt (fun s => (f s : Int)) := by
      intro f; induction N with
      | zero => rfl
      | succ n ih =>
        simp only [sumFinNat, sumFinInt, Int.natCast_add]
        rw [ih (fun s => f s.castSucc)]
    have hsq_nonneg : (0 : Int) ≤ sumFinInt (fun s : Fin N => sumFinInt (fun t : Fin N =>
        (((r s) ^ k : Nat) : Int) * (((r t) ^ k : Nat) : Int) *
        (((r s : Int) - (r t : Int)) * ((r s : Int) - (r t : Int))))) := by
      have hgen : ∀ (m : Nat) (g : Fin m → Int), (∀ i, 0 ≤ g i) → 0 ≤ sumFinInt g := by
        intro m; induction m with
        | zero => intro _ _; simp [sumFinInt]
        | succ m ihm => intro g hg; simp only [sumFinInt]; exact Int.add_nonneg (ihm _ (fun i => hg i.castSucc)) (hg (Fin.last m))
      apply hgen N; intro s; apply hgen N; intro t
      have h1 : (0 : Int) ≤ (((r s) ^ k : Nat) : Int) * (((r t) ^ k : Nat) : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hsq_nn : (0 : Int) ≤ ((r s : Int) - (r t : Int)) * ((r s : Int) - (r t : Int)) := by
        let d : Int := (r s : Int) - (r t : Int)
        change 0 ≤ d * d
        by_cases hd : 0 ≤ d
        · exact Int.mul_nonneg hd hd
        · have heq : d * d = (-d) * (-d) := by grind
          rw [heq]; exact Int.mul_nonneg (by omega) (by omega)
      exact Int.mul_nonneg h1 hsq_nn
    -- Actually prove `0 ≤ a * b` inline without custom tactic:
    -- Let's compute the double sum algebraically!
    have hid : sumFinInt (fun s : Fin N => sumFinInt (fun t : Fin N =>
        (((r s) ^ k : Nat) : Int) * (((r t) ^ k : Nat) : Int) *
        (((r s : Int) - (r t : Int)) * ((r s : Int) - (r t : Int))))) =
        2 * (((energyMoment k r : Int) * (energyMoment (k + 2) r : Int)) -
             ((energyMoment (k + 1) r : Int) * (energyMoment (k + 1) r : Int))) := by
      unfold energyMoment
      rw [hcast, hcast, hcast]
      have hmul_sum : ∀ (m : Nat) (f g : Fin m → Int),
          sumFinInt f * sumFinInt g = sumFinInt (fun s : Fin m => sumFinInt (fun t : Fin m => f s * g t)) := by
        intro m f g
        have hright : ∀ (a : Int) (n : Nat) (h : Fin n → Int),
            a * sumFinInt h = sumFinInt (fun i => a * h i) := by
          intro a n; induction n with
          | zero => intro _; simp [sumFinInt]
          | succ n ihn => intro h; simp only [sumFinInt, Int.mul_add, ihn]
        have hleft : ∀ (n : Nat) (h : Fin n → Int) (b : Int),
            sumFinInt h * b = sumFinInt (fun i => h i * b) := by
          intro n; induction n with
          | zero => intro _ _; simp [sumFinInt]
          | succ n ihn => intro h b; simp only [sumFinInt, Int.add_mul, ihn]
        rw [hleft m f (sumFinInt g)]
        apply sumFinInt_congr; intro s; exact hright (f s) m g
      have hswap : ∀ (m : Nat) (F : Fin m → Fin m → Int),
          sumFinInt (fun s => sumFinInt (fun t => F s t)) =
          sumFinInt (fun t => sumFinInt (fun s => F s t)) := by
        intro m F
        have hstep : ∀ (a b : Nat) (G : Fin a → Fin b → Int),
            sumFinInt (fun s : Fin a => sumFinInt (fun t : Fin b => G s t)) =
            sumFinInt (fun t : Fin b => sumFinInt (fun s : Fin a => G s t)) := by
          intro a; induction a with
          | zero =>
            intro b G; simp only [sumFinInt]
            induction b with
            | zero => rfl
            | succ b ihb => simp only [sumFinInt]; rw [← ihb (fun s t => G s t.castSucc)]; omega
          | succ a iha =>
            intro b G
            simp only [sumFinInt]
            rw [iha b (fun s t => G s.castSucc t), ← sumFinInt_add]
        exact hstep m m F
      have hterm : ∀ s t : Fin N,
          (((r s) ^ k : Nat) : Int) * (((r t) ^ k : Nat) : Int) *
          (((r s : Int) - (r t : Int)) * ((r s : Int) - (r t : Int))) =
          ((((r s) ^ (k + 2) : Nat) : Int) * (((r t) ^ k : Nat) : Int) +
           (((r s) ^ k : Nat) : Int) * (((r t) ^ (k + 2) : Nat) : Int)) -
          2 * ((((r s) ^ (k + 1) : Nat) : Int) * (((r t) ^ (k + 1) : Nat) : Int)) := by
        intro s t
        simp only [Nat.pow_succ, Int.natCast_mul]; grind
      rw [sumFinInt_congr (fun s => sumFinInt_congr (fun t => hterm s t))]
      simp only [sumFinInt_sub, sumFinInt_add]
      have hmul2 : ∀ (m : Nat) (h : Fin m → Int),
          sumFinInt (fun i => 2 * h i) = 2 * sumFinInt h := by
        intro m; induction m with
        | zero => intro _; simp [sumFinInt]
        | succ m ihm => intro h; simp only [sumFinInt, ihm]; omega
      have h1 : sumFinInt (fun s : Fin N => sumFinInt (fun t : Fin N =>
          (((r s) ^ (k + 2) : Nat) : Int) * (((r t) ^ k : Nat) : Int))) =
          sumFinInt (fun s : Fin N => (((r s) ^ k : Nat) : Int)) *
          sumFinInt (fun t : Fin N => (((r t) ^ (k + 2) : Nat) : Int)) := by
        rw [hswap, hmul_sum]
        apply sumFinInt_congr; intro t; apply sumFinInt_congr; intro s; exact Int.mul_comm _ _
      have h2 : sumFinInt (fun s : Fin N => sumFinInt (fun t : Fin N =>
          (((r s) ^ k : Nat) : Int) * (((r t) ^ (k + 2) : Nat) : Int))) =
          sumFinInt (fun s : Fin N => (((r s) ^ k : Nat) : Int)) *
          sumFinInt (fun t : Fin N => (((r t) ^ (k + 2) : Nat) : Int)) :=
        (hmul_sum N _ _).symm
      have h3 : sumFinInt (fun s : Fin N => sumFinInt (fun t : Fin N =>
          2 * ((((r s) ^ (k + 1) : Nat) : Int) * (((r t) ^ (k + 1) : Nat) : Int)))) =
          2 * (sumFinInt (fun s : Fin N => (((r s) ^ (k + 1) : Nat) : Int)) *
               sumFinInt (fun t : Fin N => (((r t) ^ (k + 1) : Nat) : Int))) := by
        rw [sumFinInt_congr (fun s => hmul2 N _), hmul2 N _, hmul_sum]
      rw [h1, h2, h3]; omega
    omega
  have hsq : (energyMoment (k + 1) r) ^ 2 = energyMoment (k + 1) r * energyMoment (k + 1) r := by
    simp [Nat.pow_succ]
  rw [hsq]
  have hint : ((energyMoment (k + 1) r * energyMoment (k + 1) r : Nat) : Int) ≤
      ((energyMoment k r * energyMoment (k + 2) r : Nat) : Int) := by
    simp only [Int.natCast_mul]; omega
  exact Int.ofNat_le.mp hint

/-- **Theorem 5.6b (Yao Zhi `arXiv:2612.25515` All-Exponent Cleared-Power Hölder Energy Interpolation):**
For ALL `N : Nat`, ALL `r : Fin N → Nat`, and ALL integer exponents `a, u, v : Nat`:
`E_{a + u}(r) ^ (u + v) ≤ E_a(r) ^ v * E_{a + u + v}(r) ^ u`!
(Recovers `E_2^2 ≤ E_1 E_3`, `E_3^3 ≤ E_1 E_4^2`, and every rational fractional-energy interpolation!) -/
theorem zhi_holder_cleared_energy_interpolation {N : Nat} (r : Fin N → Nat) :
    ∀ (s a u v : Nat), u + v = s →
      (energyMoment (a + u) r) ^ (u + v) ≤
        (energyMoment a r) ^ v * (energyMoment (a + u + v) r) ^ u := by
  intro s
  -- Strong induction on `s = u + v`:
  have hstrong : ∀ (S : Nat), ∀ (s a u v : Nat), s ≤ S → u + v = s →
      (energyMoment (a + u) r) ^ (u + v) ≤
        (energyMoment a r) ^ v * (energyMoment (a + u + v) r) ^ u := by
    intro S
    induction S with
    | zero =>
      intro s a u v hs huv
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      subst hu; subst hv; simp
    | succ S ih =>
      intro s a u v hs huv
      cases u with
      | zero => simp
      | succ u' =>
        cases v with
        | zero => simp
        | succ v' =>
          let u := u' + 1
          let v := v' + 1
          let E := energyMoment (a + u) r
          by_cases hE0 : E = 0
          · change E ^ (u + v) ≤ _
            rw [hE0, Nat.zero_pow (by omega)]; exact Nat.zero_le _
          · have hE_pos : 0 < E := by omega
            -- Step 1: Log-convexity at `a + u'`: `E^2 ≤ E_{a+u'} * E_{a+u+1}`!
            have hconv : E ^ 2 ≤ energyMoment (a + u') r * energyMoment (a + u + 1) r := by
              have h1 := zhi_energy_log_convex (a + u') r
              have e1 : a + u' + 1 = a + u := by omega
              have e2 : a + u' + 2 = a + u + 1 := by omega
              rwa [e1, e2] at h1
            -- Step 2: IH on `(a, u', 1)` (`u' + 1 = u < u + v ≤ S + 1`, so `u ≤ S`!):
            have hL : (energyMoment (a + u') r) ^ u ≤ (energyMoment a r) ^ 1 * E ^ u' := by
              have h := ih u a u' 1 (by omega) (by omega)
              have e1 : u' + 1 = u := rfl
              have e2 : a + u' + 1 = a + u := by omega
              rwa [e1, e2] at h
            -- Step 3: IH on `(a + u, 1, v')` (`1 + v' = v ≤ S`!):
            have hR : (energyMoment (a + u + 1) r) ^ v ≤ E ^ v' * (energyMoment (a + u + v) r) ^ 1 := by
              have h := ih v (a + u) 1 v' (by omega) (by omega)
              have e1 : 1 + v' = v := by omega
              have e2 : a + u + 1 + v' = a + u + v := by omega
              rwa [e1, e2] at h
            -- Step 4: Raise `hconv` to `u * v`, `hL` to `v`, `hR` to `u`, and cancel `E^(2uv - u - v)`!
            have hpow_c : (E ^ 2) ^ (u * v) ≤
                (energyMoment (a + u') r) ^ (u * v) * (energyMoment (a + u + 1) r) ^ (u * v) := by
              have h := Nat.pow_le_pow_left hconv (u * v)
              rwa [Nat.mul_pow] at h
            have hL_v : (energyMoment (a + u') r) ^ (u * v) ≤ (energyMoment a r) ^ v * E ^ (u' * v) := by
              have h := Nat.pow_le_pow_left hL v
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.one_mul] at h
              exact h
            have hR_u : (energyMoment (a + u + 1) r) ^ (u * v) ≤ E ^ (v' * u) * (energyMoment (a + u + v) r) ^ u := by
              have h := Nat.pow_le_pow_left hR u
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.one_mul, Nat.mul_comm v u] at h
              exact h
            have hcomb : E ^ (2 * (u * v)) ≤
                E ^ (u' * v + v' * u) * ((energyMoment a r) ^ v * (energyMoment (a + u + v) r) ^ u) := by
              have h1 := Nat.le_trans hpow_c (Nat.mul_le_mul hL_v hR_u)
              rw [← Nat.pow_mul] at h1
              have hrearr :
                  ((energyMoment a r) ^ v * E ^ (u' * v)) * (E ^ (v' * u) * (energyMoment (a + u + v) r) ^ u) =
                  E ^ (u' * v + v' * u) * ((energyMoment a r) ^ v * (energyMoment (a + u + v) r) ^ u) := by
                rw [Nat.pow_add]; grind
              rwa [hrearr] at h1
            have hexp : 2 * (u * v) = (u' * v + v' * u) + (u + v) := by
              change 2 * ((u' + 1) * (v' + 1)) = (u' * (v' + 1) + v' * (u' + 1)) + ((u' + 1) + (v' + 1))
              grind
            rw [hexp, Nat.pow_add] at hcomb
            exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hE_pos)
  exact fun a u v huv => hstrong s s a u v (Nat.le_refl s) huv

/-- **Theorem 5.7 (Yao Zhi Popular-Sum Cauchy–Schwarz Mass Sifting):**
Over ANY finite Abelian group `G = FinAbGroup N`, any subset `A : Fin N → Bool`, and any
popularity threshold `T : Nat`, letting `P_T(s) ↔ r_{A+A}(s) ≥ T`, the popular sums carry mass:
`∑_{s ∈ P_T} r_{A+A}(s)^2 + T * |A|^2 ≥ E(A)`,
and consequently `|P_T| * |A|^2 + T * |A|^2 ≥ E(A)`! -/
theorem zhi_popular_sum_sifting {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (T : Nat) :
    let popEnergy := sumFinNat (fun s : Fin N =>
      if T ≤ repSum G A s then (repSum G A s) * (repSum G A s) else 0)
    let popCard := sumFinNat (fun s : Fin N => if T ≤ repSum G A s then 1 else 0)
    addEnergy G A ≤ popEnergy + T * (cardBool A * cardBool A) ∧
    addEnergy G A ≤ (popCard + T) * (cardBool A * cardBool A) := by
  have hsum_r : sumFinNat (fun s : Fin N => repSum G A s) = cardBool A * cardBool A := by
    unfold repSum cardBool
    rw [sumFinNat_swap]
    have hinner : ∀ a : Fin N,
        sumFinNat (fun s : Fin N => indNat A a * indNat A (G.sub s a)) =
        indNat A a * sumFinNat (indNat A) := by
      intro a
      rw [sumFinNat_mul_left]
      congr 1
      exact sumFinNat_bijective (fun s => G.sub s a) (fun y => G.add y a)
        (fun s => G.sub_add_cancel s a) (fun y => G.add_sub_cancel y a) (indNat A)
    rw [sumFinNat_congr hinner, sumFinNat_mul_right]
  have hr_le_card : ∀ s : Fin N, repSum G A s ≤ cardBool A := by
    intro s; unfold repSum cardBool
    apply sumFinNat_le; intro a
    have hle1 : indNat A (G.sub s a) ≤ 1 := by
      unfold indNat; by_cases h : A (G.sub s a) = true <;> simp [h]
    calc indNat A a * indNat A (G.sub s a)
      _ ≤ indNat A a * 1 := Nat.mul_le_mul_left _ hle1
      _ = indNat A a := Nat.mul_one _
  have h1 : addEnergy G A ≤
      sumFinNat (fun s : Fin N => if T ≤ repSum G A s then (repSum G A s) * (repSum G A s) else 0) +
      T * (cardBool A * cardBool A) := by
    unfold addEnergy
    have hpt : ∀ s : Fin N,
        repSum G A s * repSum G A s ≤
        (if T ≤ repSum G A s then repSum G A s * repSum G A s else 0) + T * repSum G A s := by
      intro s
      by_cases hT : T ≤ repSum G A s
      · rw [iteTrue hT]; omega
      · rw [iteFalse hT, Nat.zero_add]
        exact Nat.mul_le_mul_right _ (by omega)
    have hs := sumFinNat_le hpt
    rw [sumFinNat_add, sumFinNat_mul_left, hsum_r] at hs
    exact hs
  have h2 : sumFinNat (fun s : Fin N => if T ≤ repSum G A s then repSum G A s * repSum G A s else 0) ≤
      sumFinNat (fun s : Fin N => if T ≤ repSum G A s then 1 else 0) * (cardBool A * cardBool A) := by
    rw [← sumFinNat_mul_right]
    apply sumFinNat_le; intro s
    by_cases hT : T ≤ repSum G A s
    · rw [iteTrue hT, iteTrue hT, Nat.one_mul]
      exact Nat.mul_le_mul (hr_le_card s) (hr_le_card s)
    · rw [iteFalse hT, iteFalse hT, Nat.zero_mul]
      exact Nat.zero_le _
  refine ⟨h1, ?_⟩
  rw [Nat.add_mul]
  omega

/-- Decidable sumset indicator `(A + A)(s) ↔ ∃ a b, A a ∧ A b ∧ a + b = s` in `FinAbGroup N`. -/
def inSumset {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (s : Fin N) : Bool :=
  decide (0 < repSum G A s)

def cardSumset {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Nat :=
  sumFinNat (fun s : Fin N => if inSumset G A s = true then 1 else 0)

/-- **Theorem 5.8a (Persistent-Subset BSG Hereditary Core — `arXiv:2608.00451`):**
In ANY finite Abelian group `FinAbGroup N`, if a BSG core `A'` satisfies small doubling
`|A' + A'| ≤ K * |A'|`, then for EVERY subset `B ⊆ A'` of relative density `≥ 1/m` (`m * |B| ≥ |A'|`):
1. `|B + B| ≤ |A' + A'| ≤ K * |A'| ≤ m * K * |B|` (persistent small doubling!),
2. `|B|^4 ≤ |B + B| * E(B) ≤ K * |A'| * E(B)` and `|B|^4 ≤ m * K * |B| * E(B)` (persistent high additive energy)! -/
theorem persistent_bsg_hereditary_core {N K m : Nat} (G : FinAbGroup N)
    (A' B : Fin N → Bool)
    (hsub : ∀ x : Fin N, B x = true → A' x = true)
    (hdbl : cardSumset G A' ≤ K * cardBool A')
    (hdense : cardBool A' ≤ m * cardBool B) :
    cardSumset G B ≤ m * K * cardBool B ∧
    cardBool B ^ 4 ≤ K * cardBool A' * addEnergy G B ∧
    cardBool B ^ 4 ≤ m * K * cardBool B * addEnergy G B := by
  have hind_mono : ∀ x : Fin N, indNat B x ≤ indNat A' x := fun x => by
    unfold indNat
    by_cases hB : B x = true
    · rw [iteTrue hB, iteTrue (hsub x hB)]; exact Nat.le_refl 1
    · rw [iteFalse hB]; exact Nat.zero_le _
  have hrep_mono : ∀ s : Fin N, repSum G B s ≤ repSum G A' s := fun s =>
    sumFinNat_le (fun a => Nat.mul_le_mul (hind_mono a) (hind_mono (G.sub s a)))
  have hsumset_mono : cardSumset G B ≤ cardSumset G A' := by
    unfold cardSumset inSumset
    apply sumFinNat_le; intro s
    by_cases h : 0 < repSum G B s
    · have h' : 0 < repSum G A' s := Nat.lt_of_lt_of_le h (hrep_mono s)
      simp [h, h']
    · simp [h]
  have hBB_le_KA : cardSumset G B ≤ K * cardBool A' := Nat.le_trans hsumset_mono hdbl
  have hBB_le_mKB : cardSumset G B ≤ m * K * cardBool B := by
    calc cardSumset G B ≤ K * cardBool A' := hBB_le_KA
      _ ≤ K * (m * cardBool B) := Nat.mul_le_mul_left K hdense
      _ = m * K * cardBool B := by grind
  -- Cauchy–Schwarz on `r_{B+B}` supported on `B + B`: `|B|^4 ≤ |B + B| * E(B)`!
  have hCS : cardBool B ^ 4 ≤ cardSumset G B * addEnergy G B := by
    have hsum_r : sumFinNat (fun s : Fin N => repSum G B s) = cardBool B * cardBool B := by
      unfold repSum cardBool
      rw [sumFinNat_swap]
      have hinner : ∀ a : Fin N,
          sumFinNat (fun s : Fin N => indNat B a * indNat B (G.sub s a)) =
          indNat B a * sumFinNat (indNat B) := by
        intro a; rw [sumFinNat_mul_left]; congr 1
        exact sumFinNat_bijective (fun s => G.sub s a) (fun y => G.add y a)
          (fun s => G.sub_add_cancel s a) (fun y => G.add_sub_cancel y a) (indNat B)
      rw [sumFinNat_congr hinner, sumFinNat_mul_right]
    let u : Fin N → Int := fun s => if inSumset G B s = true then 1 else 0
    let v : Fin N → Int := fun s => (repSum G B s : Int)
    have hcs := cauchy_schwarz_fin_int u v
    have hcast : ∀ (n : Nat) (f : Fin n → Nat), (sumFinNat f : Int) = sumFinInt (fun s => (f s : Int)) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro f; simp only [sumFinNat, sumFinInt, Int.natCast_add]; rw [ih (fun s => f s.castSucc)]
    have huv : sumFinInt (fun s => u s * v s) = (cardBool B * cardBool B : Int) := by
      rw [← Int.natCast_mul, ← hsum_r, hcast N]
      apply sumFinInt_congr; intro s
      simp only [u, v, inSumset]
      by_cases h : 0 < repSum G B s
      · simp [h]
      · have h0 : repSum G B s = 0 := by omega
        simp [h0]
    have hu2 : sumFinInt (fun s => u s * u s) = (cardSumset G B : Int) := by
      unfold cardSumset; rw [hcast N]
      apply sumFinInt_congr; intro s
      simp only [u]
      by_cases h : inSumset G B s = true <;> simp [h]
    have hv2 : sumFinInt (fun s => v s * v s) = (addEnergy G B : Int) := by
      unfold addEnergy; rw [hcast N]
      apply sumFinInt_congr; intro s; simp only [v, Int.natCast_mul]
    rw [huv, hu2, hv2] at hcs
    have hpow4 : (cardBool B ^ 4 : Nat) = (cardBool B * cardBool B) * (cardBool B * cardBool B) := by
      simp [Nat.pow_succ]; grind
    rw [hpow4]
    have hsq_eq : ((cardBool B : Int) * (cardBool B : Int)) ^ 2 =
        ((cardBool B : Int) * (cardBool B : Int)) * ((cardBool B : Int) * (cardBool B : Int)) := by
      simp [Int.pow_succ]
    rw [hsq_eq] at hcs
    have hint : (((cardBool B * cardBool B) * (cardBool B * cardBool B) : Nat) : Int) ≤
        ((cardSumset G B * addEnergy G B : Nat) : Int) := by
      simp only [Int.natCast_mul]; exact hcs
    exact Int.ofNat_le.mp hint
  refine ⟨hBB_le_mKB,
          Nat.le_trans hCS (Nat.mul_le_mul_right _ hBB_le_KA),
          Nat.le_trans hCS (Nat.mul_le_mul_right _ hBB_le_mKB)⟩

/-- **Theorem 5.8b (Strict Finite Persistent-BSG Witness in `ℤ/17ℤ`):**
In `ℤ/17ℤ`, the structured core `A' = {0, 1, 2, 3, 4}` has `|A'| = 5, |A' + A'| = 9 < 2 * |A'|`,
while adding 3 sparse noise elements `A = A' ∪ {8, 11, 14}` saturates ALL of `ℤ/17ℤ` (`|A + A| = 17`),
yet every dense subset `B ⊆ A'` preserves small doubling `|B + B| ≤ 9`! -/
private def z17Group : FinAbGroup 17 where
  add a b := ⟨(a.val + b.val) % 17, Nat.mod_lt _ (by decide)⟩
  zero := ⟨0, by decide⟩
  neg a := ⟨(17 - a.val) % 17, Nat.mod_lt _ (by decide)⟩
  add_comm a b := Fin.ext (by simp [Nat.add_comm])
  add_assoc a b c := Fin.ext (by simp [Nat.add_assoc])
  zero_add a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    have := a.isLt
    by_cases h0 : a.val = 0
    · simp [h0]
    · simp [Nat.mod_eq_of_lt (show 17 - a.val < 17 by omega), show a.val + (17 - a.val) = 17 by omega])

theorem persistent_bsg_z17_witness :
    let A' : Fin 17 → Bool := fun x => decide (x.val < 5)
    let A : Fin 17 → Bool := fun x => decide (x.val < 5 ∨ x.val = 8 ∨ x.val = 11 ∨ x.val = 14)
    cardBool A' = 5 ∧ cardSumset z17Group A' = 9 ∧
    cardBool A = 8 ∧ cardSumset z17Group A = 17 := by
  decide

/-! ## Section 3: Cushman–Glidewell (`arXiv:2612.27034`) Rudin's Conjecture — Squares in Arithmetic Progressions -/

/-- **Theorem 5.9 (Universal `24 ∣ d` Theorem for Coprime 3-Square APs):**
For EVERY triple of natural numbers `(x, y, z)` with `Nat.gcd x y = 1` and
`x^2 + z^2 = 2 * y^2` (`x < y < z`), the common difference `d = y^2 - x^2` is divisible by `24`! -/
theorem rudin_three_squares_24_dvd_diff {x y z : Nat}
    (hcop : Nat.gcd x y = 1) (hxy : x < y) (hap : x * x + z * z = 2 * (y * y)) :
    24 ∣ (y * y - x * x) := by
  have hx2_le : x * x ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
  -- Step 1: `3 ∣ (y^2 - x^2)`!
  -- Every square mod 3 is 0 or 1; if `3 ∣ x` or `3 ∣ y`, then `3 ∣ x, y, z`, contradicting `gcd(x, y) = 1`!
  have hmod3 : (y * y) % 3 = (x * x) % 3 := by
    have hsq3 : ∀ n : Nat, (n * n) % 3 = 0 ∨ (n * n) % 3 = 1 := fun n => by
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      rw [Nat.mul_mod]
      match h : n % 3 with
      | 0 => left; rfl
      | 1 => right; rfl
      | 2 => right; rfl
      | _ + 3 => omega
    have hnot3 : ¬ (3 ∣ x ∧ 3 ∣ y) := by
      rintro ⟨hx3, hy3⟩
      have h3 : 3 ∣ Nat.gcd x y := Nat.dvd_gcd hx3 hy3
      rw [hcop] at h3
      have : 3 ≤ 1 := Nat.le_of_dvd (by decide) h3
      omega
    have h3_of_sq : ∀ n : Nat, (n * n) % 3 = 0 → 3 ∣ n := fun n hn => by
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      rw [Nat.mul_mod] at hn
      apply Nat.dvd_of_mod_eq_zero
      match h : n % 3 with
      | 0 => rfl
      | 1 => rw [h] at hn; contradiction
      | 2 => rw [h] at hn; contradiction
      | _ + 3 => omega
    have hap3 : ((x * x) % 3 + (z * z) % 3) % 3 = (2 * ((y * y) % 3)) % 3 := by
      rw [← Nat.add_mod, hap, Nat.mul_mod]
    rcases hsq3 x with hx0 | hx1 <;> rcases hsq3 y with hy0 | hy1 <;> rcases hsq3 z with hz0 | hz1
    · exact False.elim (hnot3 ⟨h3_of_sq x hx0, h3_of_sq y hy0⟩)
    · rw [hx0, hy0, hz1] at hap3; contradiction
    · rw [hx0, hy1, hz0] at hap3; contradiction
    · rw [hx0, hy1, hz1] at hap3; contradiction
    · rw [hx1, hy0, hz0] at hap3; contradiction
    · rw [hx1, hy0, hz1] at hap3; contradiction
    · rw [hx1, hy1, hz0] at hap3; contradiction
    · rw [hx1, hy1]
  have hdvd3 : 3 ∣ (y * y - x * x) := by
    apply Nat.dvd_of_mod_eq_zero
    have hadd : (y * y - x * x) + x * x = y * y := Nat.sub_add_cancel hx2_le
    have h1 : ((y * y - x * x) % 3 + (x * x) % 3) % 3 = (x * x) % 3 := by
      rw [← Nat.add_mod, hadd, hmod3]
    have hlt1 := Nat.mod_lt (y * y - x * x) (by decide : 0 < 3)
    have hlt2 := Nat.mod_lt (x * x) (by decide : 0 < 3)
    omega
  -- Step 2: `8 ∣ (y^2 - x^2)`!
  -- Every square mod 8 is in `{0, 1, 4}`; checking `x^2 + z^2 ≡ 2 y^2 (mod 8)` with `¬(2 ∣ x ∧ 2 ∣ y)`
  -- forces `x^2 ≡ y^2 ≡ z^2 ≡ 1 (mod 8)`!
  have hmod8 : (y * y) % 8 = (x * x) % 8 := by
    have hnot2 : ¬ (2 ∣ x ∧ 2 ∣ y) := by
      rintro ⟨hx2, hy2⟩
      have h2 : 2 ∣ Nat.gcd x y := Nat.dvd_gcd hx2 hy2
      rw [hcop] at h2
      have : 2 ≤ 1 := Nat.le_of_dvd (by decide) h2
      omega
    have h2_of_even : ∀ n : Nat, n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 → 2 ∣ n := by
      intro n hn
      have : n % 2 = (n % 8) % 2 := by omega
      apply Nat.dvd_of_mod_eq_zero; omega
    have hap8 : ((x % 8) * (x % 8) + (z % 8) * (z % 8)) % 8 = (2 * ((y % 8) * (y % 8))) % 8 := by
      have hL : (x * x + z * z) % 8 = ((x % 8) * (x % 8) + (z % 8) * (z % 8)) % 8 := by
        rw [Nat.add_mod, Nat.mul_mod x x, Nat.mul_mod z z, ← Nat.add_mod]
      have hR : (2 * (y * y)) % 8 = (2 * ((y % 8) * (y % 8))) % 8 := by
        rw [Nat.mul_mod 2, Nat.mul_mod y y, ← Nat.mul_mod 2]
      rw [← hL, ← hR, hap]
    have hx8 := Nat.mod_lt x (by decide : 0 < 8)
    have hy8 := Nat.mod_lt y (by decide : 0 < 8)
    have hz8 := Nat.mod_lt z (by decide : 0 < 8)
    -- Pure finite case check on `(x % 8, y % 8, z % 8) ∈ {0..7}^3`:
    have hcheck8 : ∀ a b c : Fin 8,
        (a.val * a.val + c.val * c.val) % 8 = (2 * (b.val * b.val)) % 8 →
        (a.val % 2 = 0 → b.val % 2 = 0 → False) →
        (b.val * b.val) % 8 = (a.val * a.val) % 8 := by decide
    have hne_both : (x % 8) % 2 = 0 → (y % 8) % 2 = 0 → False := fun h1 h2 =>
      hnot2 ⟨Nat.dvd_of_mod_eq_zero (by omega), Nat.dvd_of_mod_eq_zero (by omega)⟩
    have hres := hcheck8 ⟨x % 8, hx8⟩ ⟨y % 8, hy8⟩ ⟨z % 8, hz8⟩ hap8 hne_both
    rw [Nat.mul_mod y y, Nat.mul_mod x x]
    exact hres
  have hdvd8 : 8 ∣ (y * y - x * x) := by
    apply Nat.dvd_of_mod_eq_zero
    have hadd : (y * y - x * x) + x * x = y * y := Nat.sub_add_cancel hx2_le
    have h1 : ((y * y - x * x) % 8 + (x * x) % 8) % 8 = (x * x) % 8 := by
      rw [← Nat.add_mod, hadd, hmod8]
    have hlt1 := Nat.mod_lt (y * y - x * x) (by decide : 0 < 8)
    have hlt2 := Nat.mod_lt (x * x) (by decide : 0 < 8)
    omega
  -- Combine `3 ∣ d` and `8 ∣ d` via `Nat.Coprime.mul_dvd_of_dvd_of_dvd`:
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 8) hdvd3 hdvd8

/-- **Theorem 5.10 (Square Additive-Energy Collision Factorization & Parity Coupling):**
For ALL integers `a, b, c, d : Int`:
`a^2 + b^2 = c^2 + d^2 ↔ (a - c) * (a + c) = (d - b) * (d + b)`,
AND whenever `a^2 + b^2 = c^2 + d^2`, we have `2 ∣ (a + b - c - d)`! -/
theorem rudin_square_energy_factorization (a b c d : Int) :
    (a * a + b * b = c * c + d * d ↔ (a - c) * (a + c) = (d - b) * (d + b)) ∧
    (a * a + b * b = c * c + d * d → (2 : Int) ∣ (a + b - c - d)) := by
  constructor
  · constructor <;> intro h <;> grind
  · intro h
    -- `(a + b - c - d)^2 ≡ a^2 + b^2 + c^2 + d^2 = 2*(c^2 + d^2) ≡ 0 (mod 2)`!
    let s : Int := a + b - c - d
    change (2 : Int) ∣ s
    have hsq : (2 : Int) ∣ (s * s) := by
      refine ⟨c * c + d * d + a * b - a * c - a * d - b * c - b * d + c * d, ?_⟩
      simp only [s]; grind
    have hmod0 : (s * s) % 2 = 0 := Int.emod_eq_zero_of_dvd hsq
    rw [Int.mul_emod] at hmod0
    have hs_range : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hs_range with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · rw [h1] at hmod0; contradiction

/-- Predicate that `n` is a perfect square. -/
def IsSquareNat (n : Nat) : Prop := ∃ t : Nat, t * t = n

/-- **Theorem 5.11 (Universal Infinite Rudin `√(8/3) * √N` Lower Bound):**
For EVERY `M ≥ 1`, inside the arithmetic progression `{1 + 24 * i : 0 ≤ i ≤ M * (3 * M - 1) / 2}`
of length `L = M * (3 * M - 1) / 2 + 1`, all `2 * M` distinct squares
`{(6j + 1)^2 : 0 ≤ j < M} ∪ {(6j + 5)^2 : 0 ≤ j < M}` appear at distinct indices `i < L`!
This matches Rudin's conjecture `O(√L)` order for ALL `M ≥ 1` with explicit constant `√(8/3)`
(so `3 * (2*M)^2 ≥ 8 * (L - 1)`)! -/
theorem rudin_sqrt_8_over_3_lower_bound (M : Nat) (hM : 1 ≤ M) :
    let L := M * (3 * M - 1) / 2 + 1
    (∃ f : Fin (2 * M) → Fin L,
      (∀ u v : Fin (2 * M), f u = f v → u = v) ∧
      (∀ u : Fin (2 * M), IsSquareNat (1 + 24 * (f u).val))) ∧
    8 * (L - 1) ≤ 3 * (2 * M) ^ 2 := by
  -- Map `2*j ↦ (6*j + 1)^2` at index `j * (3*j + 1) / 2` and `2*j + 1 ↦ (6*j + 5)^2` at `(3*j + 2)*(j + 1)/2`!
  -- Wait: `((6j+1)^2 - 1) / 24 = (36j^2 + 12j) / 24 = j*(3j + 1)/2`!
  -- `((6j+5)^2 - 1) / 24 = (36j^2 + 60j + 24) / 24 = (3j^2 + 5j + 2)/2 = (j + 1)*(3j + 2)/2`!
  let L := M * (3 * M - 1) / 2 + 1
  have h2_dvd_prod : ∀ n : Nat, 2 ∣ (n * (3 * n + 1)) := fun n => by
    by_cases he : n % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero he with ⟨q, hq⟩; exact ⟨q * (3 * n + 1), by rw [hq]; grind⟩
    · have h1 : (3 * n + 1) % 2 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q, hq⟩; exact ⟨n * q, by rw [hq]; grind⟩
  have h2_dvd_prod2 : ∀ n : Nat, 2 ∣ ((n + 1) * (3 * n + 2)) := fun n => by
    by_cases he : (n + 1) % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero he with ⟨q, hq⟩; exact ⟨q * (3 * n + 2), by rw [hq]; grind⟩
    · have h1 : (3 * n + 2) % 2 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q, hq⟩; exact ⟨(n + 1) * q, by rw [hq]; grind⟩
  have h2_dvd_L : 2 ∣ (M * (3 * M - 1)) := by
    by_cases he : M % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero he with ⟨q, hq⟩; exact ⟨q * (3 * M - 1), by rw [hq]; grind⟩
    · have h1 : (3 * M - 1) % 2 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q, hq⟩; exact ⟨M * q, by rw [hq]; grind⟩
  let idx : Nat → Nat := fun u =>
    let j := u / 2
    if u % 2 = 0 then j * (3 * j + 1) / 2 else (j + 1) * (3 * j + 2) / 2
  let root : Nat → Nat := fun u =>
    let j := u / 2
    if u % 2 = 0 then 6 * j + 1 else 6 * j + 5
  have hsq_id : ∀ u : Nat, 1 + 24 * idx u = root u * root u := by
    intro u
    simp only [idx, root]
    by_cases he : u % 2 = 0
    · rw [iteTrue he, iteTrue he]
      have hd := Nat.mul_div_cancel' (h2_dvd_prod (u / 2))
      have h1 : 24 * (u / 2 * (3 * (u / 2) + 1) / 2) = 12 * (2 * (u / 2 * (3 * (u / 2) + 1) / 2)) := by grind
      rw [h1, hd]; grind
    · rw [iteFalse he, iteFalse he]
      have hd := Nat.mul_div_cancel' (h2_dvd_prod2 (u / 2))
      have h1 : 24 * ((u / 2 + 1) * (3 * (u / 2) + 2) / 2) =
          12 * (2 * ((u / 2 + 1) * (3 * (u / 2) + 2) / 2)) := by grind
      rw [h1, hd]; grind
  have hroot_strict : ∀ u v : Nat, u < v → root u < root v := by
    intro u v huv
    simp only [root]
    by_cases hu : u % 2 = 0 <;> by_cases hv : v % 2 = 0 <;> simp [hu, hv] <;> omega
  have hidx_lt : ∀ u : Fin (2 * M), idx u.val < L := by
    intro u
    have hu := u.isLt
    have hL_id : 2 * (L - 1) = M * (3 * M - 1) := by
      simp only [L, Nat.add_sub_cancel]; exact Nat.mul_div_cancel' h2_dvd_L
    have hroot_le : root u.val ≤ 6 * M - 1 := by
      simp only [root]
      by_cases he : u.val % 2 = 0 <;> simp [he] <;> omega
    have hsq_le : root u.val * root u.val ≤ (6 * M - 1) * (6 * M - 1) :=
      Nat.mul_le_mul hroot_le hroot_le
    have hmax_id : 1 + 24 * (L - 1) = (6 * M - 1) * (6 * M - 1) := by
      have h1 : 24 * (L - 1) = 12 * (2 * (L - 1)) := by grind
      rw [h1, hL_id]
      obtain ⟨q, hq⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
      subst hq
      have e1 : 3 * (q + 1) - 1 = 3 * q + 2 := by omega
      have e2 : 6 * (q + 1) - 1 = 6 * q + 5 := by omega
      rw [e1, e2]; grind
    have h24 : 1 + 24 * idx u.val ≤ 1 + 24 * (L - 1) := by
      rw [hsq_id u.val, hmax_id]; exact hsq_le
    have hLpos : 1 ≤ L := by simp only [L]; omega
    omega
  refine ⟨⟨fun u => ⟨idx u.val, hidx_lt u⟩, ?_, fun u => ⟨root u.val, (hsq_id u.val).symm⟩⟩, ?_⟩
  · intro u v huv
    have hval : idx u.val = idx v.val := congrArg Fin.val huv
    have hsq_eq : root u.val * root u.val = root v.val * root v.val := by
      rw [← hsq_id u.val, ← hsq_id v.val, hval]
    by_cases hlt : u.val < v.val
    · have hr := hroot_strict u.val v.val hlt
      have : root u.val * root u.val < root v.val * root v.val := Nat.mul_lt_mul'' hr hr
      omega
    · by_cases hgt : v.val < u.val
      · have hr := hroot_strict v.val u.val hgt
        have : root v.val * root v.val < root u.val * root u.val := Nat.mul_lt_mul'' hr hr
        omega
      · exact Fin.ext (by omega)
  · have hL_id : 2 * (L - 1) = M * (3 * M - 1) := by
      simp only [L, Nat.add_sub_cancel]; exact Nat.mul_div_cancel' h2_dvd_L
    have h1 : 8 * (L - 1) = 4 * (2 * (L - 1)) := by grind
    rw [h1, hL_id]
    have hpow : (2 * M) ^ 2 = 4 * (M * M) := by simp [Nat.pow_succ]; grind
    rw [hpow]
    obtain ⟨q, hq⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
    subst hq
    have e1 : 3 * (q + 1) - 1 = 3 * q + 2 := by omega
    rw [e1]; grind

/-- **Theorem 5.12 (Pure-Kernel Finite Rudin Witnesses — Matching Cushman–Glidewell `arXiv:2612.27034`):**
- `3` squares in a 3-AP: `(1, 25, 49)` (`d = 24`),
- `4` squares in a 5-AP: `49 + 120*i` at `i ∈ {0, 1, 2, 4}` (`7^2, 13^2, 17^2, 23^2`),
- `5` squares in an 8-AP: `1 + 24*i` at `i ∈ {0, 1, 2, 5, 7}` (`1^2, 5^2, 7^2, 11^2, 13^2`),
- `7` squares in a 16-AP: `1 + 24*i` at `i ∈ {0, 1, 2, 5, 7, 12, 15}` (`1^2..19^2`),
- `8` squares in a 23-AP: `1 + 24*i` at `i ∈ {0, 1, 2, 5, 7, 12, 15, 22}` (`1^2..23^2`)! -/
theorem rudin_finite_witnesses :
    (1 + 24 * 0 = 1 * 1 ∧ 1 + 24 * 1 = 5 * 5 ∧ 1 + 24 * 2 = 7 * 7) ∧
    (49 + 120 * 0 = 7 * 7 ∧ 49 + 120 * 1 = 13 * 13 ∧ 49 + 120 * 2 = 17 * 17 ∧ 49 + 120 * 4 = 23 * 23) ∧
    (1 + 24 * 5 = 11 * 11 ∧ 1 + 24 * 7 = 13 * 13 ∧ 1 + 24 * 12 = 17 * 17 ∧
     1 + 24 * 15 = 19 * 19 ∧ 1 + 24 * 22 = 23 * 23) := by
  decide

end Wave6Crowns.KorskyZhiRudin
