-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-!
# `Wave6Crowns.FpCore` — Zero-Mathlib Prime-Field Arithmetic, Vandermonde Annihilation & Exact Counting

Self-contained zero-Mathlib Lean 4.36.0 core providing:
1. Constructive primality (`IsPrimeNat`), constructive extended Euclidean Bézout inverse (`extGcd`),
   and prime-field cancellation over `Int` / `Fin p`.
2. **5×5 Vandermonde Annihilation Lemma** (`poly4_vanish_at_5`) over `𝔽_p`: any degree-≤ 4 polynomial
   vanishing modulo `p` at 5 pairwise-distinct residues has all 5 coefficients divisible by `p`.
3. **Quadratic Root Bound** (`quadratic_roots_le_two`) over `𝔽_p`: any non-degenerate quadratic
   modulo a prime `p` has at most 2 roots in `Fin p`.
4. Exact finite sums (`sumFinNat`, `sumFinInt`, `countFin`), sum swapping, bijection invariance,
   and exact integer / `Nat` Cauchy–Schwarz inequalities.
-/

namespace Wave6Crowns

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Constructive extended Euclidean algorithm returning `(u, v)` with `u * a + v * b = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let (u, v) := extGcd (b % (a + 1)) (a + 1)
    (v - ((b / (a + 1) : Nat) : Int) * u, u)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcd_spec (a b : Nat) :
    let (u, v) := extGcd a b
    u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  induction a, b using extGcd.induct with
  | case1 b =>
    simp [extGcd]
  | case2 a b ih =>
    simp only [extGcd]
    have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := by
      rw [Nat.gcd_rec (a + 1) b]
    rw [hgcd]
    have hdiv : (b : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) + ((b % (a + 1) : Nat) : Int) := by
      have h := Nat.div_add_mod b (a + 1)
      have h1 : ((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) = b := h
      have h2 : (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) := by
        exact congrArg Nat.cast h1
      simp only [Int.natCast_add, Int.natCast_mul] at h2
      grind
    grind

/-- Euclid's lemma for `IsPrimeNat`: if `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg with h1 | hp_eq
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (h : ((p : Int) ∣ a * b)) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases prime_dvd_mul hp hnat with ha | hb
  · left; exact Int.ofNat_dvd_left.mpr ha
  · right; exact Int.ofNat_dvd_left.mpr hb

/-- Prime field congruence `a ≡ b [MOD p]` in `Int`. -/
def ModEqP (p : Nat) (a b : Int) : Prop := (p : Int) ∣ (a - b)

theorem modEqP_refl (p : Nat) (a : Int) : ModEqP p a a := by
  simp [ModEqP]

theorem modEqP_symm {p : Nat} {a b : Int} (h : ModEqP p a b) : ModEqP p b a := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by grind⟩

theorem modEqP_trans {p : Nat} {a b c : Int} (h1 : ModEqP p a b) (h2 : ModEqP p b c) :
    ModEqP p a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

theorem modEqP_add {p : Nat} {a b c d : Int} (h1 : ModEqP p a b) (h2 : ModEqP p c d) :
    ModEqP p (a + c) (b + d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

theorem modEqP_sub {p : Nat} {a b c d : Int} (h1 : ModEqP p a b) (h2 : ModEqP p c d) :
    ModEqP p (a - c) (b - d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by grind⟩

theorem modEqP_mul {p : Nat} {a b c d : Int} (h1 : ModEqP p a b) (h2 : ModEqP p c d) :
    ModEqP p (a * c) (b * d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 * c + b * k2, by grind⟩

/-- Constructive Bézout modular inverse for `a : Int` with `¬ (p : Int) ∣ a` when `p` is prime. -/
theorem exists_mod_inv_int {p : Nat} (hp : IsPrimeNat p) {a : Int} (ha : ¬ ((p : Int) ∣ a)) :
    ∃ inv : Int, ModEqP p (a * inv) 1 := by
  have hna : ¬ (p ∣ a.natAbs) := fun h => ha (Int.ofNat_dvd_left.mpr h)
  have hcop : Nat.gcd p a.natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.natAbs) with h1 | h2
    · exact h1
    · exfalso; apply hna; rw [← h2]; exact Nat.gcd_dvd_right p a.natAbs
  have hspec := extGcd_spec p a.natAbs
  rw [hcop] at hspec
  let u := (extGcd p a.natAbs).1
  let v := (extGcd p a.natAbs).2
  have huv : u * (p : Int) + v * (a.natAbs : Int) = 1 := hspec
  by_cases hnonneg : 0 ≤ a
  · have ha_eq : (a.natAbs : Int) = a := Int.natAbs_of_nonneg hnonneg
    rw [ha_eq] at huv
    exact ⟨v, ⟨-u, by grind⟩⟩
  · have ha_eq : (a.natAbs : Int) = -a := by omega
    rw [ha_eq] at huv
    exact ⟨-v, ⟨-u, by grind⟩⟩

/-- Constructive modular inverse on `Fin p` for nonzero `a : Fin p`. -/
def modInvFin {p : Nat} (a : Fin p) : Fin p :=
  if h : p = 0 then a
  else
    let v := (extGcd p a.val).2
    let r := ((v % (p : Int)) + (p : Int)) % (p : Int)
    ⟨r.toNat % p, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

theorem modInvFin_mul {p : Nat} (hp : IsPrimeNat p) (a : Fin p) (ha : a.val ≠ 0) :
    (a.val * (modInvFin a).val) % p = 1 := by
  have hp0 : p ≠ 0 := by have := hp.1; omega
  have hna : ¬ (p ∣ a.val) := by
    intro hd
    rcases hd with ⟨k, hk⟩
    have hlt := a.isLt
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k' =>
        have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega
    rw [hk0, Nat.mul_zero] at hk
    exact ha hk
  have hcop : Nat.gcd p a.val = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.val) with h1 | h2
    · exact h1
    · exfalso; apply hna
      have hd := Nat.gcd_dvd_right p a.val
      rwa [h2] at hd
  have hspec := extGcd_spec p a.val
  rw [hcop] at hspec
  simp only [modInvFin, hp0, dite_false]
  let v := (extGcd p a.val).2
  let u := (extGcd p a.val).1
  have huv : u * (p : Int) + v * (a.val : Int) = 1 := hspec
  have hpos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let r := ((v % (p : Int)) + (p : Int)) % (p : Int)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (p : Int) := Int.emod_lt_of_pos _ hpos
  have hr_toNat : (r.toNat : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hr_mod : r.toNat % p = r.toNat := Nat.mod_eq_of_lt (by omega)
  have hr_equiv : (p : Int) ∣ (r - v) := by
    have h1 : (r - v) % (p : Int) = 0 := by
      simp only [r]
      rw [Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      simp
    exact Int.dvd_of_emod_eq_zero h1
  have hprod_equiv : (p : Int) ∣ ((a.val : Int) * (r.toNat % p : Nat) - 1) := by
    rw [hr_mod, hr_toNat]
    rcases hr_equiv with ⟨t, ht⟩
    exact ⟨(a.val : Int) * t - u, by grind⟩
  have hp_ge2 := hp.1
  have hmod_int : (((a.val * (r.toNat % p) : Nat) : Int)) % (p : Int) = 1 := by
    rcases hprod_equiv with ⟨q, hq⟩
    have hcast : ((a.val * (r.toNat % p) : Nat) : Int) = 1 + (p : Int) * q := by
      simp only [Int.natCast_mul] at hq ⊢; omega
    rw [hcast, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_nat : ((a.val * (r.toNat % p) % p : Nat) : Int) = 1 := by
    rw [Int.natCast_emod]
    exact hmod_int
  exact Int.ofNat.inj hmod_nat

/-- Finite-field cancellation: if `p ∣ a * x` and `¬ p ∣ a`, then `p ∣ x`. -/
theorem prime_cancel_left {p : Nat} (hp : IsPrimeNat p) {a x : Int}
    (ha : ¬ ((p : Int) ∣ a)) (h : (p : Int) ∣ a * x) : (p : Int) ∣ x := by
  rcases prime_dvd_mul_int hp h with hpa | hpx
  · exact absurd hpa ha
  · exact hpx

/-- Polynomial evaluation helpers for degrees 2, 3, and 4 over `Int`. -/
def evalPoly2 (c0 c1 c2 x : Int) : Int :=
  c0 + c1 * x + c2 * x * x

def evalPoly3 (c0 c1 c2 c3 x : Int) : Int :=
  c0 + c1 * x + c2 * x * x + c3 * x * x * x

def evalPoly4 (c0 c1 c2 c3 c4 x : Int) : Int :=
  c0 + c1 * x + c2 * x * x + c3 * x * x * x + c4 * x * x * x * x

theorem poly2_vanish_at_3 {p : Nat} (hp : IsPrimeNat p)
    {c0 c1 c2 s0 s1 s2 : Int}
    (h01 : ¬ ((p : Int) ∣ (s1 - s0)))
    (h02 : ¬ ((p : Int) ∣ (s2 - s0)))
    (h12 : ¬ ((p : Int) ∣ (s2 - s1)))
    (e0 : (p : Int) ∣ evalPoly2 c0 c1 c2 s0)
    (e1 : (p : Int) ∣ evalPoly2 c0 c1 c2 s1)
    (e2 : (p : Int) ∣ evalPoly2 c0 c1 c2 s2) :
    (p : Int) ∣ c0 ∧ (p : Int) ∣ c1 ∧ (p : Int) ∣ c2 := by
  have hd1 : (p : Int) ∣ (s1 - s0) * (c1 + c2 * (s1 + s0)) := by
    have heq : (s1 - s0) * (c1 + c2 * (s1 + s0)) =
        evalPoly2 c0 c1 c2 s1 - evalPoly2 c0 c1 c2 s0 := by simp [evalPoly2]; grind
    rw [heq]; exact Int.dvd_sub e1 e0
  have hd2 : (p : Int) ∣ (s2 - s0) * (c1 + c2 * (s2 + s0)) := by
    have heq : (s2 - s0) * (c1 + c2 * (s2 + s0)) =
        evalPoly2 c0 c1 c2 s2 - evalPoly2 c0 c1 c2 s0 := by simp [evalPoly2]; grind
    rw [heq]; exact Int.dvd_sub e2 e0
  have q1 : (p : Int) ∣ c1 + c2 * (s1 + s0) := prime_cancel_left hp h01 hd1
  have q2 : (p : Int) ∣ c1 + c2 * (s2 + s0) := prime_cancel_left hp h02 hd2
  have hc2_mul : (p : Int) ∣ (s2 - s1) * c2 := by
    have heq : (s2 - s1) * c2 = (c1 + c2 * (s2 + s0)) - (c1 + c2 * (s1 + s0)) := by grind
    rw [heq]; exact Int.dvd_sub q2 q1
  have hc2 : (p : Int) ∣ c2 := prime_cancel_left hp h12 hc2_mul
  have hc1 : (p : Int) ∣ c1 := by
    rcases q1 with ⟨k1, hk1⟩
    rcases hc2 with ⟨k2, hk2⟩
    exact ⟨k1 - k2 * (s1 + s0), by grind⟩
  have hc0 : (p : Int) ∣ c0 := by
    rcases e0 with ⟨k0, hk0⟩
    rcases hc1 with ⟨k1, hk1⟩
    rcases hc2 with ⟨k2, hk2⟩
    simp only [evalPoly2] at hk0
    exact ⟨k0 - k1 * s0 - k2 * s0 * s0, by grind⟩
  exact ⟨hc0, hc1, hc2⟩

theorem poly3_vanish_at_4 {p : Nat} (hp : IsPrimeNat p)
    {c0 c1 c2 c3 s0 s1 s2 s3 : Int}
    (h01 : ¬ ((p : Int) ∣ (s1 - s0)))
    (h02 : ¬ ((p : Int) ∣ (s2 - s0)))
    (h03 : ¬ ((p : Int) ∣ (s3 - s0)))
    (h12 : ¬ ((p : Int) ∣ (s2 - s1)))
    (h13 : ¬ ((p : Int) ∣ (s3 - s1)))
    (h23 : ¬ ((p : Int) ∣ (s3 - s2)))
    (e0 : (p : Int) ∣ evalPoly3 c0 c1 c2 c3 s0)
    (e1 : (p : Int) ∣ evalPoly3 c0 c1 c2 c3 s1)
    (e2 : (p : Int) ∣ evalPoly3 c0 c1 c2 c3 s2)
    (e3 : (p : Int) ∣ evalPoly3 c0 c1 c2 c3 s3) :
    (p : Int) ∣ c0 ∧ (p : Int) ∣ c1 ∧ (p : Int) ∣ c2 ∧ (p : Int) ∣ c3 := by
  let d0 := c1 + c2 * s0 + c3 * s0 * s0
  let d1 := c2 + c3 * s0
  let d2 := c3
  have hfac : ∀ x : Int,
      evalPoly3 c0 c1 c2 c3 x - evalPoly3 c0 c1 c2 c3 s0 =
        (x - s0) * evalPoly2 d0 d1 d2 x := by
    intro x; simp [evalPoly3, evalPoly2, d0, d1, d2]; grind
  have q1 : (p : Int) ∣ evalPoly2 d0 d1 d2 s1 := by
    apply prime_cancel_left hp h01; rw [← hfac s1]; exact Int.dvd_sub e1 e0
  have q2 : (p : Int) ∣ evalPoly2 d0 d1 d2 s2 := by
    apply prime_cancel_left hp h02; rw [← hfac s2]; exact Int.dvd_sub e2 e0
  have q3 : (p : Int) ∣ evalPoly2 d0 d1 d2 s3 := by
    apply prime_cancel_left hp h03; rw [← hfac s3]; exact Int.dvd_sub e3 e0
  rcases poly2_vanish_at_3 hp h12 h13 h23 q1 q2 q3 with ⟨hd0, hd1, hd2⟩
  have hc3 : (p : Int) ∣ c3 := hd2
  have hc2 : (p : Int) ∣ c2 := by
    rcases hd1 with ⟨k1, hk1⟩; rcases hc3 with ⟨k3, hk3⟩
    exact ⟨k1 - k3 * s0, by grind⟩
  have hc1 : (p : Int) ∣ c1 := by
    rcases hd0 with ⟨k0, hk0⟩; rcases hc2 with ⟨k2, hk2⟩; rcases hc3 with ⟨k3, hk3⟩
    exact ⟨k0 - k2 * s0 - k3 * s0 * s0, by grind⟩
  have hc0 : (p : Int) ∣ c0 := by
    rcases e0 with ⟨ke, hke⟩; rcases hc1 with ⟨k1, hk1⟩
    rcases hc2 with ⟨k2, hk2⟩; rcases hc3 with ⟨k3, hk3⟩
    simp only [evalPoly3] at hke
    exact ⟨ke - k1 * s0 - k2 * s0 * s0 - k3 * s0 * s0 * s0, by grind⟩
  exact ⟨hc0, hc1, hc2, hc3⟩

/-- **5×5 Vandermonde Annihilation Lemma over `𝔽_p`**:
Any degree-≤ 4 polynomial vanishing modulo a prime `p` at 5 pairwise-distinct residues
has all 5 coefficients divisible by `p`. -/
theorem poly4_vanish_at_5 {p : Nat} (hp : IsPrimeNat p)
    {c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 : Int}
    (h01 : ¬ ((p : Int) ∣ (s1 - s0)))
    (h02 : ¬ ((p : Int) ∣ (s2 - s0)))
    (h03 : ¬ ((p : Int) ∣ (s3 - s0)))
    (h04 : ¬ ((p : Int) ∣ (s4 - s0)))
    (h12 : ¬ ((p : Int) ∣ (s2 - s1)))
    (h13 : ¬ ((p : Int) ∣ (s3 - s1)))
    (h14 : ¬ ((p : Int) ∣ (s4 - s1)))
    (h23 : ¬ ((p : Int) ∣ (s3 - s2)))
    (h24 : ¬ ((p : Int) ∣ (s4 - s2)))
    (h34 : ¬ ((p : Int) ∣ (s4 - s3)))
    (e0 : (p : Int) ∣ evalPoly4 c0 c1 c2 c3 c4 s0)
    (e1 : (p : Int) ∣ evalPoly4 c0 c1 c2 c3 c4 s1)
    (e2 : (p : Int) ∣ evalPoly4 c0 c1 c2 c3 c4 s2)
    (e3 : (p : Int) ∣ evalPoly4 c0 c1 c2 c3 c4 s3)
    (e4 : (p : Int) ∣ evalPoly4 c0 c1 c2 c3 c4 s4) :
    (p : Int) ∣ c0 ∧ (p : Int) ∣ c1 ∧ (p : Int) ∣ c2 ∧ (p : Int) ∣ c3 ∧ (p : Int) ∣ c4 := by
  let d0 := c1 + c2 * s0 + c3 * s0 * s0 + c4 * s0 * s0 * s0
  let d1 := c2 + c3 * s0 + c4 * s0 * s0
  let d2 := c3 + c4 * s0
  let d3 := c4
  have hfac : ∀ x : Int,
      evalPoly4 c0 c1 c2 c3 c4 x - evalPoly4 c0 c1 c2 c3 c4 s0 =
        (x - s0) * evalPoly3 d0 d1 d2 d3 x := by
    intro x; simp [evalPoly4, evalPoly3, d0, d1, d2, d3]; grind
  have q1 : (p : Int) ∣ evalPoly3 d0 d1 d2 d3 s1 := by
    apply prime_cancel_left hp h01; rw [← hfac s1]; exact Int.dvd_sub e1 e0
  have q2 : (p : Int) ∣ evalPoly3 d0 d1 d2 d3 s2 := by
    apply prime_cancel_left hp h02; rw [← hfac s2]; exact Int.dvd_sub e2 e0
  have q3 : (p : Int) ∣ evalPoly3 d0 d1 d2 d3 s3 := by
    apply prime_cancel_left hp h03; rw [← hfac s3]; exact Int.dvd_sub e3 e0
  have q4 : (p : Int) ∣ evalPoly3 d0 d1 d2 d3 s4 := by
    apply prime_cancel_left hp h04; rw [← hfac s4]; exact Int.dvd_sub e4 e0
  rcases poly3_vanish_at_4 hp h12 h13 h14 h23 h24 h34 q1 q2 q3 q4 with ⟨hd0, hd1, hd2, hd3⟩
  have hc4 : (p : Int) ∣ c4 := hd3
  have hc3 : (p : Int) ∣ c3 := by
    rcases hd2 with ⟨k2, hk2⟩; rcases hc4 with ⟨k4, hk4⟩
    exact ⟨k2 - k4 * s0, by grind⟩
  have hc2 : (p : Int) ∣ c2 := by
    rcases hd1 with ⟨k1, hk1⟩; rcases hc3 with ⟨k3, hk3⟩; rcases hc4 with ⟨k4, hk4⟩
    exact ⟨k1 - k3 * s0 - k4 * s0 * s0, by grind⟩
  have hc1 : (p : Int) ∣ c1 := by
    rcases hd0 with ⟨k0, hk0⟩; rcases hc2 with ⟨k2, hk2⟩
    rcases hc3 with ⟨k3, hk3⟩; rcases hc4 with ⟨k4, hk4⟩
    exact ⟨k0 - k2 * s0 - k3 * s0 * s0 - k4 * s0 * s0 * s0, by grind⟩
  have hc0 : (p : Int) ∣ c0 := by
    rcases e0 with ⟨ke, hke⟩; rcases hc1 with ⟨k1, hk1⟩; rcases hc2 with ⟨k2, hk2⟩
    rcases hc3 with ⟨k3, hk3⟩; rcases hc4 with ⟨k4, hk4⟩
    simp only [evalPoly4] at hke
    exact ⟨ke - k1 * s0 - k2 * s0 * s0 - k3 * s0 * s0 * s0 - k4 * s0 * s0 * s0 * s0, by grind⟩
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- Elementary sum of `f : Fin n → Nat`. -/
def sumFinNat : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Elementary sum of `f : Fin n → Int`. -/
def sumFinInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFinNat_const (n c : Nat) : sumFinNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.succ_mul]

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih]; omega

theorem sumFinNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFinNat (fun i => c * f i) = c * sumFinNat f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.mul_add]

theorem sumFinNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFinNat (fun i => f i * c) = sumFinNat f * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp only [sumFinNat, ih, Nat.add_mul]

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat f ≤ sumFinNat g := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat f = sumFinNat g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinNat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFinNat (fun i => sumFinNat (fun j => f i j)) =
      sumFinNat (fun j => sumFinNat (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    symm
    have h0 : sumFinNat (fun _ : Fin n => 0) = 0 := by rw [sumFinNat_const]; simp
    exact h0
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih, ← sumFinNat_add]

theorem sumFinInt_const (n : Nat) (c : Int) : sumFinInt (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt, ih, Int.natCast_add]
    grind

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => simp only [sumFinInt, ih]; omega

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => simp only [sumFinInt, ih]; omega

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => simp only [sumFinInt, ih, Int.mul_add]

theorem sumFinInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt f ≤ sumFinInt g := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt f := by
  have h0 := sumFinInt_le (f := fun _ : Fin n => (0 : Int)) (g := f) h
  rw [sumFinInt_const] at h0
  simpa using h0

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinInt, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
      sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    symm
    have h0 : sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := by rw [sumFinInt_const]; simp
    exact h0
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih, ← sumFinInt_add]

theorem sumFinInt_ofNat {n : Nat} (f : Fin n → Nat) :
    sumFinInt (fun i => (f i : Int)) = (sumFinNat f : Int) := by
  induction n with
  | zero => simp [sumFinInt, sumFinNat]
  | succ k ih =>
    simp only [sumFinInt, sumFinNat, Int.natCast_add]
    rw [ih]

/-- Bijection invariance of `sumFinNat`. -/
theorem sumFinNat_bijective {m n : Nat} (e : Fin m → Fin n) (eInv : Fin n → Fin m)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ j, e (eInv j) = j) (f : Fin n → Nat) :
    sumFinNat (fun i => f (e i)) = sumFinNat f := by
  have h1 : ∀ i : Fin m, f (e i) = sumFinNat (fun j : Fin n => if e i = j then f j else 0) := by
    intro i
    have hgen : ∀ (k : Nat) (hk : k ≤ n),
        sumFinNat (fun j : Fin k => if (e i).val = j.val then f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ else 0) =
          if (e i).val < k then f (e i) else 0 := by
      intro k hk
      induction k with
      | zero => simp [sumFinNat]
      | succ k ih =>
        simp only [sumFinNat, Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk)]
        by_cases hlt : (e i).val < k
        · have hlt' : (e i).val < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : (e i).val ≠ k := Nat.ne_of_lt hlt
          simp [hlt, hlt', hne]
        · by_cases heq : (e i).val = k
          · have hfin : (⟨k, hk⟩ : Fin n) = e i := Fin.ext heq.symm
            have hlt_k : ¬ (k < k) := Nat.lt_irrefl k
            have hlt_k1 : k < k + 1 := Nat.lt_succ_self k
            rw [heq]
            simp [hlt_k, hlt_k1, hfin]
          · have hlt' : ¬ ((e i).val < k + 1) := by omega
            simp [hlt, hlt', heq]
    have hfull := hgen n (Nat.le_refl n)
    have hlt : (e i).val < n := (e i).isLt
    simp only [hlt, ite_true] at hfull
    rw [← hfull]
    apply sumFinNat_congr
    intro j
    by_cases hval : (e i).val = j.val
    · have hfeq : e i = j := Fin.ext hval
      simp [hfeq]
    · have hne : e i ≠ j := fun h => hval (congrArg Fin.val h)
      simp [hval, hne]
  have h2 : ∀ j : Fin n, f j = sumFinNat (fun i : Fin m => if e i = j then f j else 0) := by
    intro j
    have hgen : ∀ (k : Nat) (hk : k ≤ m),
        sumFinNat (fun i : Fin k => if (eInv j).val = i.val then f j else 0) =
          if (eInv j).val < k then f j else 0 := by
      intro k hk
      induction k with
      | zero => simp [sumFinNat]
      | succ k ih =>
        simp only [sumFinNat, Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk)]
        by_cases hlt : (eInv j).val < k
        · have hlt' : (eInv j).val < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : (eInv j).val ≠ k := Nat.ne_of_lt hlt
          simp [hlt, hlt', hne]
        · by_cases heq : (eInv j).val = k
          · have hlt_k : ¬ (k < k) := Nat.lt_irrefl k
            have hlt_k1 : k < k + 1 := Nat.lt_succ_self k
            rw [heq]
            simp [hlt_k, hlt_k1]
          · have hlt' : ¬ ((eInv j).val < k + 1) := by omega
            simp [hlt, hlt', heq]
    have hfull := hgen m (Nat.le_refl m)
    have hlt : (eInv j).val < m := (eInv j).isLt
    simp only [hlt, ite_true] at hfull
    calc f j
      _ = sumFinNat (fun i : Fin m => if (eInv j).val = i.val then f j else 0) := hfull.symm
      _ = sumFinNat (fun i : Fin m => if e i = j then f j else 0) := by
          apply sumFinNat_congr
          intro i
          have hiff : e i = j ↔ (eInv j).val = i.val := by
            constructor
            · intro h; rw [← h, hL]
            · intro h
              have hi : eInv j = i := Fin.ext h
              rw [← hi, hR]
          by_cases hcond : e i = j
          · have hcond2 : (eInv j).val = i.val := hiff.mp hcond
            simp only [hcond, hcond2, ite_true]
          · have hcond2 : ¬ ((eInv j).val = i.val) := fun h => hcond (hiff.mpr h)
            simp only [hcond, hcond2, ite_false]
  calc sumFinNat (fun i => f (e i))
    _ = sumFinNat (fun i => sumFinNat (fun j => if e i = j then f j else 0)) :=
        sumFinNat_congr h1
    _ = sumFinNat (fun j => sumFinNat (fun i => if e i = j then f j else 0)) :=
        sumFinNat_swap _
    _ = sumFinNat f := sumFinNat_congr (fun j => (h2 j).symm)

/-- Count of `i : Fin n` satisfying a decidable predicate `P`. -/
def countFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Nat :=
  sumFinNat (fun i => if P i then 1 else 0)

theorem countFin_le_card {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    countFin P ≤ n := by
  have h := sumFinNat_le (f := fun i : Fin n => if P i then 1 else 0) (g := fun _ => 1)
    (fun i => by split <;> omega)
  rw [sumFinNat_const, Nat.mul_one] at h
  exact h

theorem countFin_mono {n : Nat} {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q i) : countFin P ≤ countFin Q := by
  apply sumFinNat_le
  intro i
  by_cases hp : P i
  · simp [hp, h i hp]
  · simp [hp]

theorem countFin_congr {n : Nat} {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ Q i) : countFin P = countFin Q := by
  apply sumFinNat_congr
  intro i
  by_cases hp : P i
  · simp [hp, (h i).mp hp]
  · have hq : ¬ Q i := fun q => hp ((h i).mpr q)
    simp [hp, hq]

/-- If `P` holds for at most one `i : Fin n`, then `countFin P ≤ 1`. -/
theorem countFin_le_one {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (huniq : ∀ i j : Fin n, P i → P j → i = j) : countFin P ≤ 1 := by
  induction n with
  | zero => simp [countFin, sumFinNat]
  | succ n ih =>
    simp only [countFin, sumFinNat]
    by_cases hlast : P (Fin.last n)
    · have hzero : ∀ i : Fin n, ¬ P i.castSucc := by
        intro i hi
        have heq := huniq i.castSucc (Fin.last n) hi hlast
        have hval : i.castSucc.val = (Fin.last n).val := congrArg Fin.val heq
        have hi_lt : i.val < n := i.isLt
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        omega
      have hsum0 : sumFinNat (fun i : Fin n => if P i.castSucc then 1 else 0) = 0 := by
        have hc := sumFinNat_congr (n := n)
          (f := fun i : Fin n => if P i.castSucc then 1 else 0)
          (g := fun _ => 0)
          (fun i => by simp [hzero i])
        rw [hc, sumFinNat_const]; simp
      simp [hlast, hsum0]
    · have hle := ih (P := fun i : Fin n => P i.castSucc) (fun i j hi hj => by
        have heq := huniq i.castSucc j.castSucc hi hj
        have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at hv
        exact Fin.ext hv)
      simp [hlast, countFin] at hle ⊢
      exact hle

/-- If `P` holds for at most two `i : Fin n`, then `countFin P ≤ 2`. -/
theorem countFin_le_two {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (h2 : ∀ i j k : Fin n, P i → P j → P k → i = j ∨ i = k ∨ j = k) : countFin P ≤ 2 := by
  induction n with
  | zero => simp [countFin, sumFinNat]
  | succ n ih =>
    simp only [countFin, sumFinNat]
    by_cases hlast : P (Fin.last n)
    · have hrest : countFin (fun i : Fin n => P i.castSucc) ≤ 1 := by
        apply countFin_le_one
        intro i j hi hj
        rcases h2 i.castSucc j.castSucc (Fin.last n) hi hj hlast with h1 | h2' | h3
        · have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val h1
          simp only [Fin.val_castSucc] at hv; exact Fin.ext hv
        · exfalso
          have hv : i.castSucc.val = (Fin.last n).val := congrArg Fin.val h2'
          have hi_lt : i.val < n := i.isLt
          simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
        · exfalso
          have hv : j.castSucc.val = (Fin.last n).val := congrArg Fin.val h3
          have hj_lt : j.val < n := j.isLt
          simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
      simp [hlast, countFin] at hrest ⊢
      omega
    · have hle := ih (P := fun i : Fin n => P i.castSucc) (fun i j k hi hj hk => by
        rcases h2 i.castSucc j.castSucc k.castSucc hi hj hk with h1 | h2' | h3
        · left; have hv := congrArg Fin.val h1; simp only [Fin.val_castSucc] at hv; exact Fin.ext hv
        · right; left; have hv := congrArg Fin.val h2'; simp only [Fin.val_castSucc] at hv; exact Fin.ext hv
        · right; right; have hv := congrArg Fin.val h3; simp only [Fin.val_castSucc] at hv; exact Fin.ext hv)
      simp [hlast, countFin] at hle ⊢
      exact hle

/-- Exact quadratic root bound over `𝔽_p`: any `a*x^2 + b*x + c ≡ 0 (mod p)` with `p ∤ a`
has at most 2 roots in `Fin p`. -/
theorem quadratic_roots_le_two {p : Nat} (hp : IsPrimeNat p) {a b c : Int}
    (ha : ¬ ((p : Int) ∣ a)) :
    countFin (fun x : Fin p => (p : Int) ∣ (a * (x.val : Int) * (x.val : Int) + b * (x.val : Int) + c)) ≤ 2 := by
  apply countFin_le_two
  intro i j k hi hj hk
  by_cases hij : i = j
  · exact Or.inl hij
  · by_cases hik : i = k
    · exact Or.inr (Or.inl hik)
    · by_cases hjk : j = k
      · exact Or.inr (Or.inr hjk)
      · exfalso
        have hne : ∀ u v : Fin p, u ≠ v → ¬ ((p : Int) ∣ ((v.val : Int) - (u.val : Int))) := by
          intro u v huv hd
          rcases hd with ⟨q, hq⟩
          have hu := u.isLt
          have hv := v.isLt
          have hq0 : q = 0 := by
            by_cases hqp : q ≥ 1
            · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega)
              omega
            · by_cases hqn : q ≤ -1
              · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hqn (by omega)
                omega
              · omega
          rw [hq0, Int.mul_zero] at hq
          exact huv (Fin.ext (by omega))
        have h01 := hne i j hij
        have h02 := hne i k hik
        have h12 := hne j k hjk
        have e0 : (p : Int) ∣ evalPoly2 c b a (i.val : Int) := by
          have : evalPoly2 c b a (i.val : Int) = a * (i.val : Int) * (i.val : Int) + b * (i.val : Int) + c := by
            simp [evalPoly2]; grind
          rw [this]; exact hi
        have e1 : (p : Int) ∣ evalPoly2 c b a (j.val : Int) := by
          have : evalPoly2 c b a (j.val : Int) = a * (j.val : Int) * (j.val : Int) + b * (j.val : Int) + c := by
            simp [evalPoly2]; grind
          rw [this]; exact hj
        have e2 : (p : Int) ∣ evalPoly2 c b a (k.val : Int) := by
          have : evalPoly2 c b a (k.val : Int) = a * (k.val : Int) * (k.val : Int) + b * (k.val : Int) + c := by
            simp [evalPoly2]; grind
          rw [this]; exact hk
        have hc := (poly2_vanish_at_3 hp h01 h02 h12 e0 e1 e2).2.2
        exact ha hc

/-- Exact integer Cauchy–Schwarz inequality on `Fin n`:
`(∑ f_i g_i)^2 ≤ (∑ f_i^2) * (∑ g_i^2)` (pure `Int`, zero Mathlib). -/
theorem cauchy_schwarz_fin_int {n : Nat} (f g : Fin n → Int) :
    (sumFinInt (fun i => f i * g i)) ^ 2 ≤
      sumFinInt (fun i => f i * f i) * sumFinInt (fun i => g i * g i) := by
  have hlag : 0 ≤ sumFinInt (fun i => sumFinInt (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) := by
    apply sumFinInt_nonneg; intro i
    apply sumFinInt_nonneg; intro j
    have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
      by_cases hz : 0 ≤ z
      · exact Int.mul_nonneg hz hz
      · have hneg : 0 ≤ -z := by omega
        have heq : z * z = (-z) * (-z) := by grind
        rw [heq]; exact Int.mul_nonneg hneg hneg
    exact hsq _
  have hexp :
      sumFinInt (fun i => sumFinInt (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      2 * (sumFinInt (fun i => f i * f i) * sumFinInt (fun i => g i * g i) -
           sumFinInt (fun i => f i * g i) * sumFinInt (fun i => f i * g i)) := by
    have hpt : ∀ i j : Fin n,
        (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; grind
    rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j => hpt i j))]
    have s1 : sumFinInt (fun i => sumFinInt (fun j => (f i * f i) * (g j * g j))) =
        sumFinInt (fun i => f i * f i) * sumFinInt (fun j => g j * g j) := by
      rw [sumFinInt_congr (fun i => sumFinInt_mul_left (f i * f i) (fun j => g j * g j))]
      rw [sumFinInt_congr (fun i => Int.mul_comm (f i * f i) _), sumFinInt_mul_left, Int.mul_comm]
    have s2 : sumFinInt (fun i => sumFinInt (fun j => (f j * f j) * (g i * g i))) =
        sumFinInt (fun i => f i * f i) * sumFinInt (fun j => g j * g j) := by
      rw [sumFinInt_swap]; exact s1
    have s3 : sumFinInt (fun i => sumFinInt (fun j => 2 * ((f i * g i) * (f j * g j)))) =
        2 * (sumFinInt (fun i => f i * g i) * sumFinInt (fun j => f j * g j)) := by
      rw [sumFinInt_congr (fun i => by rw [sumFinInt_mul_left, sumFinInt_mul_left]), sumFinInt_mul_left]
      congr 1
      rw [sumFinInt_congr (fun i => Int.mul_comm (f i * g i) _), sumFinInt_mul_left, Int.mul_comm]
    have hsplit : sumFinInt (fun i => sumFinInt (fun j =>
        (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)))) =
        sumFinInt (fun i => sumFinInt (fun j => (f i * f i) * (g j * g j))) +
        sumFinInt (fun i => sumFinInt (fun j => (f j * f j) * (g i * g i))) -
        sumFinInt (fun i => sumFinInt (fun j => 2 * ((f i * g i) * (f j * g j)))) := by
      rw [sumFinInt_congr (fun i => by rw [sumFinInt_sub, sumFinInt_add]), sumFinInt_sub, sumFinInt_add]
    rw [hsplit, s1, s2, s3]
    omega
  have hpow : (sumFinInt (fun i => f i * g i)) ^ 2 =
      sumFinInt (fun i => f i * g i) * sumFinInt (fun i => f i * g i) := by
    simp [Int.pow_succ]
  rw [hpow]
  omega

/-- Exact `Nat` Cauchy–Schwarz: `(∑ f_i)^2 ≤ n * ∑ f_i^2`. -/
theorem cauchy_schwarz_fin_nat_ones {n : Nat} (f : Fin n → Nat) :
    (sumFinNat f) ^ 2 ≤ n * sumFinNat (fun i => f i * f i) := by
  have hint := cauchy_schwarz_fin_int (fun i => (f i : Int)) (fun _ => 1)
  have h1 : sumFinInt (fun i => (f i : Int) * 1) = (sumFinNat f : Int) := by
    rw [sumFinInt_congr (fun i => Int.mul_one _), sumFinInt_ofNat]
  have h2 : sumFinInt (fun i => (f i : Int) * (f i : Int)) = (sumFinNat (fun i => f i * f i) : Int) := by
    rw [sumFinInt_congr (fun i => (Int.natCast_mul (f i) (f i)).symm), sumFinInt_ofNat]
  have h3 : sumFinInt (fun _ : Fin n => (1 : Int) * 1) = (n : Int) := by
    rw [sumFinInt_congr (fun _ => Int.mul_one _), sumFinInt_const, Int.mul_one]
  rw [h1, h2, h3] at hint
  have hsq : ((sumFinNat f : Int) ^ 2) = (((sumFinNat f) ^ 2 : Nat) : Int) := by
    simp [Int.pow_succ, Nat.pow_succ, Int.natCast_mul]
  rw [hsq] at hint
  have hmul : ((sumFinNat (fun i => f i * f i) : Int) * (n : Int)) =
      (((n * sumFinNat (fun i => f i * f i)) : Nat) : Int) := by
    rw [Int.mul_comm, Int.natCast_mul]
  rw [hmul] at hint
  exact Int.ofNat_le.mp hint

end Wave6Crowns
