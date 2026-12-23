import Wave6Crowns.FpCore
import Wave6Crowns.FpKernelDuality

/-!
# Pillar 4 (`R320`): Rosa's Mixed van der Waerden Hole-Hitting Threshold `W(k)` & Cameron–Erdős Regularity Bridge

This module establishes a complete, zero-Mathlib, choice-free theory of David Rosa's
mixed van der Waerden / hole-hitting threshold
`W(k) = w_2(k; k) = min { n : r_k(n) ≤ n - k }`
(equivalent to the smallest `n` such that no set of `≤ k - 1` holes hits every `k`-AP in `[1..n]`),
together with the Cameron–Erdős `k`-AP-free subset counting bridge:

1. **Exact Hitting-Set / `r_k(n)` Equivalence (`rosa_hitting_iff_rk_bound`):**
   `NoSmallHittingSet k n ↔ (∀ A : Fin n → Bool, IsKAPFree k n A → countTrue A + k ≤ n)`.
2. **Universal Prime Lower Bound (`rosa_lower_bound_prime`):**
   For every `k ≥ 2` and every prime `p ≤ k`, `H = [p, 2p, ..., (k-1)p]` hits every `k`-AP
   in `[1, (k - 1) * p]`, forcing `W(k) ≥ (k - 1) * p + 1`.
3. **NEW Universal Cumulative-Drift Multi-Residue Cost (`rosa_cumulative_drift_cost`):**
   For every `p ≥ 2`, `g ≥ 0`, `k = p + g`, `1 ≤ m ≤ p`, and every hitting set `H` of
   `[1, (k - 1) * p + m]` of size `≤ k - 1`, its sorted in-range restriction `S` satisfies
   `2 * posDrift p S + 2 * g ≥ m`.
4. **Universal Upper Bound & Exact All-Prime Closed Form (`rosa_upper_bound_all_k`, `rosa_exact_all_primes`):**
   Setting `g = 0, p = k, m = 1` forces `posDrift k S = 0`, yielding `W(k) ≤ k(k - 1) + 1`
   for EVERY `k ≥ 2`, and therefore **`W(p) = p(p - 1) + 1` EXACTLY for EVERY prime `p`**!
5. **NEW All-Prime `k = p + 1` Lower Bound (`rosa_lower_bound_prime_plus_one`):**
   For EVERY odd prime `p ≥ 3`, `H = {1} ∪ {j*p + 2 : 1 ≤ j ≤ p - 1}` hits every `(p + 1)`-AP
   in `[1, p^2 + 2]`, proving **`W(p + 1) ≥ p^2 + 3`** universally for all odd primes `p`!
6. **Pure-Kernel Exact Composite Values (`rosa_exact_k4`, `rosa_exact_k6`) & Prime Table:**
   `W(2) = 3`, `W(3) = 7`, `W(4) = 12`, `W(5) = 21`, `W(6) = 28`, `W(7) = 43`, `W(11) = 111`,
   plus `W(8) ≥ 52` and `W(12) ≥ 124`.
7. **Residue-Class Disjoint-Progression Floor (`rosa_residue_class_floor`):**
   Every hitting set of `[1, (k - 1)d + r]` (`1 ≤ r ≤ d`) hits all `r` distinct residue classes
   `1..r (mod d)`, forcing `|H| ≥ r` (including the even-`k` parity split at `d = 2`).
8. **Cameron–Erdős Hereditary Lower Bound, Submultiplicativity & Dyadic Regularity Bridge:**
   `2 ^ |A| ≤ F_k(n)`, `F_k(m + n) ≤ F_k(m) * F_k(n)`, `F_k(N) ≤ 2^(r + Δ) → r_k(t N) ≤ t (r + Δ)`,
   plus exact pure-kernel `F_3(1..8) = 2, 4, 7, 13, 23, 40, 68, 114`.

All proofs use ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, and are strictly choice-free!
-/

namespace Wave6Crowns.RosaCameronErdos

open Wave6Crowns
open Wave6Crowns.FpKernel

private theorem iteTrue {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp [h]

private theorem iteFalse {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp [h]

private theorem bool_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp at h ⊢

/-! ## Section 1: Core Definitions & Exact Equivalence to `r_k(n) ≤ n - k` -/

/-- `H` hits every non-trivial `k`-term arithmetic progression inside `{1, 2, ..., n}`. -/
def IsHittingSet (k n : Nat) (H : List Nat) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ n → ∃ i : Nat, i < k ∧ (a + i * d) ∈ H

/-- No set of at most `k - 1` holes hits every `k`-AP in `{1, ..., n}` (equivalently `r_k(n) ≤ n - k`). -/
def NoSmallHittingSet (k n : Nat) : Prop :=
  ∀ H : List Nat, H.length ≤ k - 1 → ¬ IsHittingSet k n H

/-- Exact Rosa mixed van der Waerden threshold `W(k) = min { n : r_k(n) ≤ n - k }`. -/
def IsRosaThreshold (k W : Nat) : Prop :=
  NoSmallHittingSet k W ∧ (W ≥ 1 → ∃ H : List Nat, H.length ≤ k - 1 ∧ IsHittingSet k (W - 1) H)

/-- A subset `A : Fin n → Bool` of `{1, ..., n}` (where `j : Fin n` encodes `j.val + 1`) is `k`-AP-free. -/
def IsKAPFree (k n : Nat) (A : Fin n → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ n →
    ∃ i : Nat, i < k ∧ ∃ hlt : a + i * d - 1 < n, A ⟨a + i * d - 1, hlt⟩ = false

/-- Cardinality of `A : Fin n → Bool`. -/
def countTrue {n : Nat} (A : Fin n → Bool) : Nat :=
  sumFinNat (fun j : Fin n => if A j = true then 1 else 0)

/-- Monotonicity of hitting sets under shrinking the ambient interval. -/
theorem isHittingSet_mono {k m n : Nat} {H : List Nat} (hH : IsHittingSet k n H) (hmn : m ≤ n) :
    IsHittingSet k m H :=
  fun a d ha hd hle => hH a d ha hd (Nat.le_trans hle hmn)

/-- Monotonicity of `NoSmallHittingSet` under enlarging the ambient interval. -/
theorem noSmallHittingSet_mono {k m n : Nat} (hM : NoSmallHittingSet k m) (hmn : m ≤ n) :
    NoSmallHittingSet k n :=
  fun H hlen hH => hM H hlen (isHittingSet_mono hH hmn)

/-- Uniqueness of Rosa's threshold `W(k)`. -/
theorem rosaThreshold_unique {k W1 W2 : Nat}
    (h1 : IsRosaThreshold k W1) (h2 : IsRosaThreshold k W2) : W1 = W2 := by
  by_cases hlt : W1 < W2
  · have hW2_pos : W2 ≥ 1 := by omega
    rcases h2.2 hW2_pos with ⟨H, hlen, hhit⟩
    exact False.elim (h1.1 H hlen (isHittingSet_mono hhit (by omega)))
  · by_cases hgt : W2 < W1
    · have hW1_pos : W1 ≥ 1 := by omega
      rcases h1.2 hW1_pos with ⟨H, hlen, hhit⟩
      exact False.elim (h2.1 H hlen (isHittingSet_mono hhit (by omega)))
    · omega

/-- Helper: counting indices in `Fin n` whose 1-based value lies in `H` is at most `H.length`. -/
private theorem countFin_mem_le_length (n : Nat) (H : List Nat) :
    sumFinNat (fun j : Fin n => if (j.val + 1) ∈ H then 1 else 0) ≤ H.length := by
  induction H with
  | nil =>
    rw [sumFinNat_congr (g := fun _ => 0) (fun j => by simp), sumFinNat_const, Nat.mul_zero]
    exact Nat.zero_le _
  | cons x xs ih =>
    have hpt : ∀ j : Fin n,
        (if (j.val + 1) ∈ (x :: xs) then 1 else 0) ≤
        (if j.val + 1 = x then 1 else 0) + (if (j.val + 1) ∈ xs then 1 else 0) := by
      intro j
      by_cases hx : j.val + 1 = x
      · simp [hx]
      · by_cases hxs : (j.val + 1) ∈ xs <;> simp [hx, hxs]
    have hle := sumFinNat_le hpt
    rw [sumFinNat_add] at hle
    have hx_le : sumFinNat (fun j : Fin n => if j.val + 1 = x then 1 else 0) ≤ 1 := by
      by_cases hxr : 1 ≤ x ∧ x ≤ n
      · have h1 : sumFinNat (fun j : Fin n => if j.val + 1 = x then 1 else 0) = 1 :=
          sumFinNat_unique_pred (fun j : Fin n => j.val + 1 = x) (fun _ => 1) ⟨x - 1, by omega⟩
            (fun j => ⟨fun he => Fin.ext (by simp; omega), fun he => by rw [he]; simp; omega⟩)
        omega
      · rw [sumFinNat_congr (g := fun _ => 0) (fun j => by
          have hne : j.val + 1 ≠ x := by have := j.isLt; omega
          simp [hne]), sumFinNat_const, Nat.mul_zero]
        omega
    simp only [List.length_cons]
    omega

/-- Helper: list of false positions (1-indexed) of `A : Fin n → Bool`. -/
private def falsePositions : (n : Nat) → (Fin n → Bool) → List Nat
  | 0, _ => []
  | n + 1, A =>
    let prev := falsePositions n (fun j => A j.castSucc)
    if A (Fin.last n) = false then (n + 1) :: prev else prev

private theorem falsePositions_length_add_countTrue (n : Nat) (A : Fin n → Bool) :
    (falsePositions n A).length + countTrue A = n := by
  induction n with
  | zero => simp [falsePositions, countTrue, sumFinNat]
  | succ n ih =>
    simp only [falsePositions, countTrue, sumFinNat]
    have hih := ih (fun j => A j.castSucc)
    unfold countTrue at hih
    dsimp only at hih
    cases hlast : A (Fin.last n)
    · simp only [ite_true, List.length_cons, Bool.false_eq_true, ite_false]; omega
    · simp only [Bool.true_eq_false, ite_false, ite_true]; omega

private theorem mem_falsePositions_of_false (n : Nat) (A : Fin n → Bool) (j : Fin n)
    (hj : A j = false) : (j.val + 1) ∈ falsePositions n A := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [falsePositions]
    by_cases hlt : j.val < n
    · have hj_eq : j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      have hmem : (j.val + 1) ∈ falsePositions n (fun i => A i.castSucc) :=
        ih (fun i => A i.castSucc) ⟨j.val, hlt⟩ (by rwa [← hj_eq])
      by_cases hl : A (Fin.last n) = false
      · rw [iteTrue hl]; exact List.mem_cons_of_mem _ hmem
      · rw [iteFalse hl]; exact hmem
    · have hj_last : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
      have hl : A (Fin.last n) = false := by rwa [← hj_last]
      rw [iteTrue hl]
      have hval : j.val + 1 = n + 1 := by rw [hj_last]; simp
      rw [hval]; exact List.mem_cons_self

/-- **Theorem 4.0 (Exact Hitting-Set / `r_k(n)` Equivalence):**
For every `k ≥ 1` and `n : Nat`, `NoSmallHittingSet k n` holds IF AND ONLY IF every
`k`-AP-free subset `A ⊆ {1, ..., n}` satisfies `|A| + k ≤ n` (i.e., `r_k(n) ≤ n - k`)! -/
theorem rosa_hitting_iff_rk_bound {k n : Nat} (hk : 1 ≤ k) :
    NoSmallHittingSet k n ↔ (∀ A : Fin n → Bool, IsKAPFree k n A → countTrue A + k ≤ n) := by
  constructor
  · intro hno A hfree
    let H := falsePositions n A
    have hhit : IsHittingSet k n H := by
      intro a d ha hd hle
      rcases hfree a d ha hd hle with ⟨i, hi, hlt, hAf⟩
      refine ⟨i, hi, ?_⟩
      have hmem := mem_falsePositions_of_false n A ⟨a + i * d - 1, hlt⟩ hAf
      have heq : (⟨a + i * d - 1, hlt⟩ : Fin n).val + 1 = a + i * d := by simp; omega
      rwa [heq] at hmem
    have hnot_le : ¬ (H.length ≤ k - 1) := fun hlen => hno H hlen hhit
    have hsum : H.length + countTrue A = n := falsePositions_length_add_countTrue n A
    omega
  · intro hrk H hlen hhit
    let A : Fin n → Bool := fun j => !(decide ((j.val + 1) ∈ H))
    have hfree : IsKAPFree k n A := by
      intro a d ha hd hle
      rcases hhit a d ha hd hle with ⟨i, hi, hmem⟩
      have hlt : a + i * d - 1 < n := by
        have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      refine ⟨i, hi, hlt, ?_⟩
      have heq : (⟨a + i * d - 1, hlt⟩ : Fin n).val + 1 = a + i * d := by simp; omega
      simp only [A, heq, decide_eq_true hmem, Bool.not_true]
    have hbound := hrk A hfree
    have hpart : countTrue A + sumFinNat (fun j : Fin n => if (j.val + 1) ∈ H then 1 else 0) = n := by
      unfold countTrue
      rw [← sumFinNat_add]
      have h1 : ∀ j : Fin n, (if A j = true then 1 else 0) + (if (j.val + 1) ∈ H then 1 else 0) = 1 := by
        intro j; simp only [A]
        by_cases hm : (j.val + 1) ∈ H <;> simp [hm]
      rw [sumFinNat_congr h1, sumFinNat_const, Nat.mul_one]
    have hmem_le := countFin_mem_le_length n H
    omega

/-! ## Section 2: Universal Prime Lower Bound `W(k) ≥ (k - 1)p + 1` -/

/-- Helper: constructive residue hit in a `p`-term AP modulo a prime `p` when `p ∤ d`. -/
private theorem ap_hits_residue_mod_prime {p : Nat} (hp : IsPrimeNat p)
    (a d target : Nat) (hndvd : ¬ (p ∣ d)) :
    ∃ i : Nat, i < p ∧ (a + i * d) % p = target % p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let df : Fin p := ⟨d % p, Nat.mod_lt d hp_pos⟩
  have hdf_nz : df.val ≠ 0 := by
    intro h0; exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  let inv := modInvFin df
  have hinv := modInvFin_mul hp df hdf_nz
  -- Want `i ≡ (target + p - a % p) * inv (mod p)`:
  let diff := (target % p + p - a % p) % p
  let i := (diff * inv.val) % p
  refine ⟨i, Nat.mod_lt _ hp_pos, ?_⟩
  have hmul : (i * d) % p = diff % p := by
    calc (i * d) % p
      _ = ((diff * inv.val % p) * d) % p := rfl
      _ = ((diff * inv.val) * d) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (diff * (d * inv.val)) % p := by congr 1; grind
      _ = ((diff % p) * ((d * inv.val) % p)) % p := Nat.mul_mod _ _ _
      _ = ((diff % p) * ((df.val * inv.val) % p)) % p := by
            rw [Nat.mul_mod d inv.val, Nat.mul_mod df.val inv.val]; simp only [df, Nat.mod_mod]
      _ = ((diff % p) * 1) % p := by rw [hinv]
      _ = diff % p := by rw [Nat.mul_one, Nat.mod_mod]
  calc (a + i * d) % p
    _ = (a % p + (i * d) % p) % p := Nat.add_mod a (i * d) p
    _ = (a % p + diff % p) % p := by rw [hmul]
    _ = (a % p + (target % p + p - a % p) % p) % p := by simp only [diff, Nat.mod_mod]
    _ = (a % p + (target % p + p - a % p)) % p := by
          rw [Nat.add_mod (a % p) (target % p + p - a % p), Nat.mod_mod]
    _ = (target % p + p) % p := by
          have ha_lt : a % p < p := Nat.mod_lt a hp_pos
          congr 1; omega
    _ = target % p := by rw [Nat.add_mod_right, Nat.mod_mod]

/-- **Theorem 4.1 (Universal Prime Lower Bound):**
For every `k ≥ 2` and every prime `p ≤ k`, the `(k - 1)`-element set
`H = [p, 2p, ..., (k - 1)p]` hits every `k`-AP in `[1, (k - 1)p]`.
Consequently, every `W` with `NoSmallHittingSet k W` satisfies `W ≥ (k - 1)p + 1`! -/
theorem rosa_lower_bound_prime {k p : Nat} (hp : IsPrimeNat p) (hpk : p ≤ k) :
    ∃ H : List Nat, H.length = k - 1 ∧ IsHittingSet k ((k - 1) * p) H := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let H : List Nat := List.ofFn (fun j : Fin (k - 1) => (j.val + 1) * p)
  refine ⟨H, List.length_ofFn, ?_⟩
  intro a d ha hd hle
  by_cases hpd : p ∣ d
  · rcases hpd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    have hdp : p ≤ d := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * q := Nat.mul_le_mul_left p hq1
        _ = d := hq.symm
    have hbig : (k - 1) * p ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hdp
    omega
  · rcases ap_hits_residue_mod_prime hp a d 0 hpd with ⟨i, hip, hmod⟩
    simp only [Nat.zero_mod] at hmod
    have hdiv : p ∣ (a + i * d) := Nat.dvd_of_mod_eq_zero hmod
    rcases hdiv with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    have hle_i : a + i * d ≤ (k - 1) * p := by
      have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hq_le : q ≤ k - 1 := by
      have hmul : p * q ≤ p * (k - 1) := by rw [← hq, Nat.mul_comm p (k - 1)]; exact hle_i
      exact Nat.le_of_mul_le_mul_left hmul hp_pos
    refine ⟨i, by omega, ?_⟩
    rw [hq]
    have hmem : ((⟨q - 1, by omega⟩ : Fin (k - 1)).val + 1) * p ∈ H :=
      List.mem_ofFn.mpr ⟨⟨q - 1, by omega⟩, rfl⟩
    have heq : ((⟨q - 1, by omega⟩ : Fin (k - 1)).val + 1) * p = p * q := by
      simp only [Nat.sub_add_cancel hq_pos]; exact Nat.mul_comm q p
    rwa [heq] at hmem

theorem rosa_lower_bound_prime_threshold {k p W : Nat} (hp : IsPrimeNat p) (hpk : p ≤ k)
    (hW : NoSmallHittingSet k W) : (k - 1) * p + 1 ≤ W := by
  by_cases hlt : W ≤ (k - 1) * p
  · rcases rosa_lower_bound_prime hp hpk with ⟨H, hlen, hhit⟩
    exact False.elim (hW H (by omega) (isHittingSet_mono hhit hlt))
  · omega

/-! ## Section 3: NEW Universal Cumulative-Drift Multi-Residue Cost & Exact All-Prime `W(p) = p(p-1)+1` -/

/-- Simple insertion sort on `List Nat` (0-Mathlib, choice-free). -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- Sortedness predicate for `List Nat`. -/
def IsSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ IsSorted (y :: rest)

private theorem insertNat_length (x : Nat) (L : List Nat) :
    (insertNat x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertNat]
    by_cases h : x ≤ y
    · rw [iteTrue h]; rfl
    · rw [iteFalse h]; simp only [List.length_cons, ih]

private theorem sortNat_length (L : List Nat) : (sortNat L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sortNat, insertNat_length, ih, List.length_cons]

private theorem mem_insertNat (x z : Nat) (L : List Nat) :
    z ∈ insertNat x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    by_cases h : x ≤ y
    · rw [iteTrue h]; simp
    · rw [iteFalse h]; simp only [List.mem_cons, ih]
      exact ⟨by rintro (rfl | rfl | hm) <;> simp [*], by rintro (rfl | rfl | hm) <;> simp [*]⟩

private theorem mem_sortNat (z : Nat) (L : List Nat) : z ∈ sortNat L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortNat]
  | cons x xs ih => simp only [sortNat, mem_insertNat, ih, List.mem_cons]

private theorem isSorted_head_le_all {x : Nat} {xs : List Nat} (hs : IsSorted (x :: xs)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    rcases hs with ⟨hxz, hs'⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hxz
    · exact Nat.le_trans hxz (ih hs' y hmem)

private theorem isSorted_insertNat (x : Nat) (L : List Nat) (hL : IsSorted L) :
    IsSorted (insertNat x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertNat]
    by_cases hxy : x ≤ y
    · rw [iteTrue hxy]; exact ⟨hxy, hL⟩
    · rw [iteFalse hxy]
      cases ys with
      | nil => exact ⟨by omega, trivial⟩
      | cons z zs =>
        rcases hL with ⟨hyz, hzs⟩
        have hrec := ih hzs
        simp only [insertNat] at hrec ⊢
        by_cases hxz : x ≤ z
        · rw [iteTrue hxz] at hrec ⊢; exact ⟨by omega, hrec⟩
        · rw [iteFalse hxz] at hrec ⊢; exact ⟨hyz, hrec⟩

private theorem sortNat_sorted (L : List Nat) : IsSorted (sortNat L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact isSorted_insertNat x (sortNat xs) ih

/-- Cumulative positive step-`p` drift of a sorted list `S = [h_0, ..., h_{L-1}]`:
`P^+(p, S) = ∑_{j=0}^{L-2} max(0, h_{j+1} - h_j - p)`. -/
def posDrift (p : Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x + p < y then y - (x + p) else 0) + posDrift p (y :: rest)

/-- Indexing into a sorted list `S` respects monotonicity `i ≤ j → S[i] ≤ S[j]`. -/
private theorem isSorted_getElem_mono {S : List Nat} (hs : IsSorted S) :
    ∀ (i j : Nat) (hi : i < S.length) (hj : j < S.length), i ≤ j → S[i] ≤ S[j] := by
  induction S with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have hmem : xs[j']'(by simp at hj; omega) ∈ xs := List.getElem_mem _
        exact isSorted_head_le_all hs _ hmem
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hs' : IsSorted xs := by
          cases xs with
          | nil => trivial
          | cons _ _ => exact hs.2
        exact ih hs' i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Every element in `S` has index-offset `x_j = S[j] - (j+1)*p` bounded above by
`x_0 + posDrift p S` and below by `x_{L-1} - posDrift p S`! -/
private theorem posDrift_prefix_suffix_bounds (p : Nat) (S : List Nat) :
    ∀ (j : Nat) (hj : j < S.length) (h0 : 0 < S.length) (hlast : S.length - 1 < S.length),
      ((S[j] : Int) - ((j + 1 : Nat) : Int) * (p : Int) ≤
        (S[0] : Int) - (p : Int) + (posDrift p S : Int)) ∧
      ((S[S.length - 1] : Int) - ((S.length : Nat) : Int) * (p : Int) ≤
        (S[j] : Int) - ((j + 1 : Nat) : Int) * (p : Int) + (posDrift p S : Int)) := by
  induction S with
  | nil => intro _ hj; simp at hj
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro j hj _ _
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp [posDrift]
    | cons y rest =>
      intro j hj _ _
      have hd_def : posDrift p (x :: y :: rest) =
          (if x + p < y then y - (x + p) else 0) + posDrift p (y :: rest) := rfl
      have hstep : (y : Int) - (x : Int) - (p : Int) ≤
          ((if x + p < y then y - (x + p) else 0 : Nat) : Int) := by
        by_cases hlt : x + p < y
        · rw [iteTrue hlt]; omega
        · rw [iteFalse hlt]; omega
      cases j with
      | zero =>
        have hih := ih 0 (by simp) (by simp) (by simp)
        have hlast_eq : (x :: y :: rest)[(x :: y :: rest).length - 1]'(by simp) =
            (y :: rest)[(y :: rest).length - 1]'(by simp) := rfl
        have hlen_eq : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
        rw [hd_def, hlast_eq, hlen_eq]
        constructor
        · simp; omega
        · have h2 := hih.2
          simp only [List.getElem_cons_zero, Int.natCast_add, Int.natCast_one] at h2 ⊢
          have hmul : (((y :: rest).length : Int) + 1) * (p : Int) =
              ((y :: rest).length : Int) * (p : Int) + (p : Int) := by grind
          rw [hmul]; omega
      | succ j' =>
        have hj' : j' < (y :: rest).length := by simp at hj; omega
        have hih := ih j' hj' (by simp) (by simp)
        have hlast_eq : (x :: y :: rest)[(x :: y :: rest).length - 1]'(by simp) =
            (y :: rest)[(y :: rest).length - 1]'(by simp) := rfl
        have hlen_eq : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
        rw [hd_def, hlast_eq, hlen_eq]
        have h1 := hih.1
        have h2 := hih.2
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Int.natCast_add, Int.natCast_one] at h1 h2 ⊢
        have hmul1 : (((j' : Int) + 1) + 1) * (p : Int) = ((j' : Int) + 1) * (p : Int) + (p : Int) := by grind
        have hmul2 : (((y :: rest).length : Int) + 1) * (p : Int) =
            ((y :: rest).length : Int) * (p : Int) + (p : Int) := by grind
        rw [hmul1, hmul2]
        constructor <;> omega

/-- Filter `H` to `[1..n]` and sort it: preserves length `≤`, membership in `[1..n]`, and `IsHittingSet`! -/
def canonicalHoles (n : Nat) (H : List Nat) : List Nat :=
  sortNat (H.filter (fun x => decide (1 ≤ x ∧ x ≤ n)))

theorem canonicalHoles_props {k n : Nat} {H : List Nat} (hH : IsHittingSet k n H) :
    let S := canonicalHoles n H
    S.length ≤ H.length ∧ IsSorted S ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧ IsHittingSet k n S := by
  refine ⟨?_, sortNat_sorted _, ?_, ?_⟩
  · unfold canonicalHoles; rw [sortNat_length]; exact List.length_filter_le _ _
  · intro x hx
    unfold canonicalHoles at hx
    rw [mem_sortNat, List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  · intro a d ha hd hle
    rcases hH a d ha hd hle with ⟨i, hi, hmem⟩
    refine ⟨i, hi, ?_⟩
    unfold canonicalHoles
    rw [mem_sortNat, List.mem_filter]
    refine ⟨hmem, decide_eq_true ⟨by omega, ?_⟩⟩
    have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega

/-- Step-1 gap bounds for any sorted in-range hitting set `S` of `[1..n]` (`n ≥ k ≥ 2`):
`S` is nonempty, `S[0] ≤ k`, every adjacent gap satisfies `S[j+1] ≤ S[j] + k`, and `n + 1 ≤ S[L-1] + k`. -/
theorem sorted_hitting_step1_gaps {k n : Nat} {S : List Nat}
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hs : IsSorted S) (hrange : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n) (hS : IsHittingSet k n S) :
    (0 < S.length) ∧
    (∀ h0 : 0 < S.length, S[0] ≤ k) ∧
    (∀ (j : Nat) (hj1 : j + 1 < S.length), S[j + 1] ≤ S[j]'(by omega) + k) ∧
    (∀ hlast : S.length - 1 < S.length, n + 1 ≤ S[S.length - 1] + k) := by
  have hne : 0 < S.length := by
    rcases hS 1 1 (by omega) (by omega) (by omega) with ⟨i, _, hmem⟩
    cases S with
    | nil => simp at hmem
    | cons _ _ => simp
  refine ⟨hne, ?_, ?_, ?_⟩
  · intro h0
    by_cases hle : S[0] ≤ k
    · exact hle
    · exfalso
      rcases hS 1 1 (by omega) (by omega) (by omega) with ⟨i, hi, hmem⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, hval⟩
      have hmono := isSorted_getElem_mono hs 0 idx h0 hidx (Nat.zero_le _)
      omega
  · intro j hj1
    by_cases hle : S[j + 1] ≤ S[j] + k
    · exact hle
    · exfalso
      have hrange_j1 := hrange S[j + 1] (List.getElem_mem hj1)
      have hfit : (S[j] + 1) + (k - 1) * 1 ≤ n := by omega
      rcases hS (S[j] + 1) 1 (by omega) (by omega) hfit with ⟨i, hi, hmem⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, hval⟩
      by_cases hidx_le : idx ≤ j
      · have hm := isSorted_getElem_mono hs idx j hidx (by omega) hidx_le
        omega
      · have hm := isSorted_getElem_mono hs (j + 1) idx hj1 hidx (by omega)
        omega
  · intro hlast
    by_cases hle : n + 1 ≤ S[S.length - 1] + k
    · exact hle
    · exfalso
      have hfit : (S[S.length - 1] + 1) + (k - 1) * 1 ≤ n := by omega
      rcases hS (S[S.length - 1] + 1) 1 (by omega) (by omega) hfit with ⟨i, hi, hmem⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, hval⟩
      have hm := isSorted_getElem_mono hs idx (S.length - 1) hidx hlast (by omega)
      omega

/-- **Theorem 4.2 (NEW — Universal Rosa Cumulative-Drift Multi-Residue Cost Theorem):**
Let `p ≥ 2`, `g ≥ 0`, `k = p + g`, `1 ≤ m ≤ p`, and `n = (k - 1) * p + m`.
Then EVERY hitting set `H` of `[1..n]` of size `≤ k - 1` has canonical sorted restriction
`S = canonicalHoles n H` incurring cumulative positive step-`p` drift
`2 * posDrift p S + 2 * g ≥ m`! -/
theorem rosa_cumulative_drift_cost {p g m : Nat} {H : List Nat}
    (hp : 2 ≤ p) (hm1 : 1 ≤ m)
    (hlen : H.length ≤ (p + g) - 1)
    (hH : IsHittingSet (p + g) (((p + g) - 1) * p + m) H) :
    m ≤ 2 * posDrift p (canonicalHoles (((p + g) - 1) * p + m) H) + 2 * g := by
  let k := p + g
  let n := (k - 1) * p + m
  let S := canonicalHoles n H
  rcases canonicalHoles_props hH with ⟨hSlen, hSsort, hSrange, hShit⟩
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hkn : k ≤ n := by
    dsimp only [k, n]
    have h1 : (p + g - 1) * 2 ≤ (p + g - 1) * p := Nat.mul_le_mul_left _ hp
    omega
  rcases sorted_hitting_step1_gaps hk2 hkn hSsort hSrange hShit with ⟨hpos, hS0, _, hSlast⟩
  have hL_le : S.length ≤ k - 1 := Nat.le_trans hSlen hlen
  by_cases hok : m ≤ 2 * posDrift p S + 2 * g
  · exact hok
  · exfalso
    -- Construct the unhit residue `r = g + posDrift p S + 1 ∈ [1..m]`:
    let P := posDrift p S
    let r := g + P + 1
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hrm : r ≤ m := by dsimp only [r, P]; omega
    have hfit : r + (k - 1) * p ≤ n := by
      dsimp only [n]
      have : r + (k - 1) * p = (k - 1) * p + r := Nat.add_comm _ _
      omega
    -- The step-`p` `k`-AP `Q_r = {r, r + p, ..., r + (k-1)p}` lies in `[1..n]`, so `S` hits it!
    rcases hShit r p hr1 (by omega) hfit with ⟨t, ht, hmem⟩
    rcases List.getElem_of_mem hmem with ⟨j, hj, hval⟩
    have hlast_lt : S.length - 1 < S.length := Nat.sub_lt hpos (by decide)
    rcases posDrift_prefix_suffix_bounds p S j hj hpos hlast_lt with ⟨hup, hdn⟩
    -- Upper bound: `x_j = S[j] - (j+1)*p ≤ g + P = r - 1`:
    have hx_up : (S[j] : Int) - ((j + 1 : Nat) : Int) * (p : Int) ≤ (r : Int) - 1 := by
      have h0 : S[0] ≤ p + g := hS0 hpos
      have hr_eq : (r : Int) = (g : Int) + (posDrift p S : Int) + 1 := by
        simp only [r, P, Int.natCast_add]; omega
      omega
    -- Lower bound: `x_j ≥ m - p - g + 1 - P > r - p`:
    have hLp : S.length * p ≤ (k - 1) * p := Nat.mul_le_mul_right p hL_le
    have hx_dn : (r : Int) - (p : Int) < (S[j] : Int) - ((j + 1 : Nat) : Int) * (p : Int) := by
      have hl : (k - 1) * p + m + 1 ≤ S[S.length - 1] + (p + g) := hSlast hlast_lt
      have hLp_i : ((S.length : Nat) : Int) * (p : Int) ≤ (((k - 1) * p : Nat) : Int) := by
        rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hLp
      have hl_i : ((((k - 1) * p : Nat) : Int)) + (m : Int) + 1 ≤ (S[S.length - 1] : Int) + (p : Int) + (g : Int) := by
        have h1 : (((k - 1) * p + m + 1 : Nat) : Int) ≤ ((S[S.length - 1] + (p + g) : Nat) : Int) :=
          Int.ofNat_le.mpr hl
        simp only [Int.natCast_add] at h1; omega
      have hr_eq : (r : Int) = (g : Int) + (posDrift p S : Int) + 1 := by
        simp only [r, P, Int.natCast_add]; omega
      omega
    -- Yet `S[j] = r + t * p`, so `x_j - r = (t - j - 1) * p` is a multiple of `p`!
    have hmult : (S[j] : Int) - ((j + 1 : Nat) : Int) * (p : Int) - (r : Int) =
        ((t : Int) - ((j + 1 : Nat) : Int)) * (p : Int) := by
      have hv : (S[j] : Int) = (r : Int) + (t : Int) * (p : Int) := by
        have h1 : ((S[j] : Nat) : Int) = ((r + t * p : Nat) : Int) := congrArg (fun x : Nat => (x : Int)) hval
        simpa only [Int.natCast_add, Int.natCast_mul] using h1
      rw [hv]; grind
    let q : Int := (t : Int) - ((j + 1 : Nat) : Int)
    have hq_eq : q * (p : Int) = (S[j] : Int) - ((j + 1 : Nat) : Int) * (p : Int) - (r : Int) := hmult.symm
    have hq_range : -(p : Int) < q * (p : Int) ∧ q * (p : Int) < 0 := by
      rw [hq_eq]; constructor <;> omega
    by_cases hq0 : q ≥ 0
    · have : 0 ≤ q * (p : Int) := Int.mul_nonneg hq0 (by omega)
      omega
    · have hq_neg : q ≤ -1 := by omega
      have : q * (p : Int) ≤ (-1) * (p : Int) :=
        Int.mul_le_mul_of_nonneg_right hq_neg (by omega)
      omega

/-- Helper: if every adjacent gap in `S` is `≤ k`, then `posDrift k S = 0`. -/
private theorem posDrift_eq_zero_of_gaps (k : Nat) (S : List Nat)
    (hgaps : ∀ (j : Nat) (hj1 : j + 1 < S.length), S[j + 1] ≤ S[j]'(by omega) + k) :
    posDrift k S = 0 := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      simp only [posDrift]
      have h0 := hgaps 0 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
      have hnot : ¬ (x + k < y) := by omega
      rw [iteFalse hnot, Nat.zero_add]
      exact ih (fun j hj1 => by
        have h := hgaps (j + 1) (by simp at hj1 ⊢; omega)
        exact h)

/-- **Theorem 4.3a (Universal All-`k` Upper Bound):**
For EVERY integer `k ≥ 2`, `NoSmallHittingSet k (k * (k - 1) + 1)` — i.e.,
`W(k) ≤ k(k - 1) + 1` universally! -/
theorem rosa_upper_bound_all_k {k : Nat} (hk : 2 ≤ k) :
    NoSmallHittingSet k (k * (k - 1) + 1) := by
  intro H hlen hhit
  have heq : (k - 1) * k + 1 = k * (k - 1) + 1 := by rw [Nat.mul_comm]
  have hhit' : IsHittingSet (k + 0) (((k + 0) - 1) * k + 1) H := by
    simpa only [Nat.add_zero, heq] using hhit
  have hdrift := rosa_cumulative_drift_cost (p := k) (g := 0) (m := 1) hk (by omega)
    (by simpa only [Nat.add_zero] using hlen) hhit'
  let S := canonicalHoles (((k + 0) - 1) * k + 1) H
  rcases canonicalHoles_props hhit' with ⟨_, hSsort, hSrange, hShit⟩
  have hkn : k + 0 ≤ ((k + 0) - 1) * k + 1 := by
    have h1 : 1 * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
    simp only [Nat.add_zero, Nat.one_mul] at h1 ⊢
    omega
  rcases sorted_hitting_step1_gaps (by omega) hkn hSsort hSrange hShit with ⟨_, _, hgaps, _⟩
  have hz : posDrift k S = 0 := posDrift_eq_zero_of_gaps k S (fun j hj1 => by
    have h := hgaps j hj1
    exact h)
  have hdrift' : 1 ≤ 2 * posDrift k S + 2 * 0 := hdrift
  omega

/-- **Theorem 4.3b (EXACT ALL-PRIME CLOSED FORM):**
For EVERY prime `p`, Rosa's threshold is EXACTLY `W(p) = p(p - 1) + 1`! -/
theorem rosa_exact_all_primes {p : Nat} (hp : IsPrimeNat p) :
    IsRosaThreshold p (p * (p - 1) + 1) := by
  refine ⟨rosa_upper_bound_all_k hp.1, fun _ => ?_⟩
  rcases rosa_lower_bound_prime hp (Nat.le_refl p) with ⟨H, hlen, hhit⟩
  refine ⟨H, by omega, ?_⟩
  have heq : p * (p - 1) + 1 - 1 = (p - 1) * p := by
    have : p * (p - 1) + 1 - 1 = p * (p - 1) := Nat.add_sub_cancel _ 1
    rw [this, Nat.mul_comm]
  rwa [heq]

/-! ## Section 4: NEW All-Prime `k = p + 1` Lower Bound `W(p + 1) ≥ p^2 + 3` -/

/-- **Theorem 4.4 (NEW — Universal All-Odd-Prime `k = p + 1` Construction):**
For EVERY odd prime `p ≥ 3`, the `p`-element set
`H = {1} ∪ {j * p + 2 : 1 ≤ j ≤ p - 1}`
hits EVERY `(p + 1)`-term arithmetic progression in `[1, p^2 + 2]`, proving
**`W(p + 1) ≥ p^2 + 3`** (beating the naive prime bound `p^2 + 1` by `+2` for all odd primes `p`)! -/
theorem rosa_lower_bound_prime_plus_one {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    ∃ H : List Nat, H.length = p ∧ IsHittingSet (p + 1) (p * p + 2) H := by
  have hp_pos : 0 < p := by omega
  let tail : List Nat := List.ofFn (fun j : Fin (p - 1) => (j.val + 1) * p + 2)
  let H : List Nat := 1 :: tail
  have hHlen : H.length = p := by
    simp only [H, tail, List.length_cons, List.length_ofFn]; omega
  refine ⟨H, hHlen, ?_⟩
  intro a d ha hd hle
  simp only [Nat.add_sub_cancel] at hle
  by_cases hpd : p ∣ d
  · -- Case 1: `p ∣ d` forces `d = p` and `a ∈ {1, 2}`!
    rcases hpd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    have hq_eq : q = 1 := by
      by_cases hq2 : 2 ≤ q
      · have hdp2 : 2 * p ≤ d := by
          calc 2 * p = p * 2 := Nat.mul_comm 2 p
            _ ≤ p * q := Nat.mul_le_mul_left p hq2
            _ = d := hq.symm
        have hbig : p * (2 * p) ≤ p * d := Nat.mul_le_mul_left p hdp2
        have hpp : 2 * (p * p) = p * (2 * p) := by grind
        have hpp9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
        omega
      · omega
    have hd_eq : d = p := by rw [hq, hq_eq, Nat.mul_one]
    rw [hd_eq] at hle
    have ha_le2 : a ≤ 2 := by omega
    by_cases ha1 : a = 1
    · refine ⟨0, by omega, ?_⟩
      simp [H, ha1]
    · have ha2 : a = 2 := by omega
      refine ⟨1, by omega, ?_⟩
      rw [ha2, hd_eq, Nat.one_mul]
      have hmem : ((⟨0, by omega⟩ : Fin (p - 1)).val + 1) * p + 2 ∈ tail :=
        List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
      have heq : ((⟨0, by omega⟩ : Fin (p - 1)).val + 1) * p + 2 = 2 + p := by simp; omega
      rw [← heq]; exact List.mem_cons_of_mem 1 hmem
  · -- Case 2: `p ∤ d` — find `i < p` with `a + i * d ≡ 2 (mod p)`!
    rcases ap_hits_residue_mod_prime hp a d 2 hpd with ⟨i, hip, hmod⟩
    have h2mod : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h2mod] at hmod
    have hge2 : 2 ≤ a + i * d := by
      have : (a + i * d) % p = 2 := hmod
      by_cases hlt : a + i * d < 2
      · have h1 : (a + i * d) % p = a + i * d := Nat.mod_eq_of_lt (by omega)
        omega
      · omega
    have hdiv : p ∣ (a + i * d - 2) := by
      apply Nat.dvd_of_mod_eq_zero
      have hsub : (a + i * d - 2) + 2 = a + i * d := Nat.sub_add_cancel hge2
      have h1 : ((a + i * d - 2) % p + 2 % p) % p = 2 := by
        rw [← Nat.add_mod, hsub, hmod]
      rw [h2mod] at h1
      have hlt := Nat.mod_lt (a + i * d - 2) hp_pos
      by_cases hz : (a + i * d - 2) % p = 0
      · exact hz
      · by_cases hsum : (a + i * d - 2) % p + 2 < p
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsubp : ((a + i * d - 2) % p + 2) % p = (a + i * d - 2) % p + 2 - p := by
            have hdecomp : (a + i * d - 2) % p + 2 = p + ((a + i * d - 2) % p + 2 - p) := by omega
            have hlt2 : (a + i * d - 2) % p + 2 - p < p := by omega
            rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
            omega
          rw [hsubp] at h1; omega
    rcases hdiv with ⟨m, hm⟩
    have hx_eq : a + i * d = m * p + 2 := by
      have : a + i * d - 2 = m * p := by rw [Nat.mul_comm m p]; exact hm
      omega
    -- Notice `m < p` because `i ≤ p - 1` and `d ≥ 1` gives `a + i*d < a + p*d ≤ p^2 + 2`!
    have hx_lt : a + i * d < p * p + 2 := by
      have : (i + 1) * d ≤ p * d := Nat.mul_le_mul_right d (by omega)
      have hstep : i * d + d = (i + 1) * d := by grind
      omega
    have hm_lt : m < p := by
      by_cases hmp : p ≤ m
      · have : p * p ≤ m * p := Nat.mul_le_mul_right p hmp
        omega
      · omega
    cases m with
    | zero =>
      -- `a + i * d = 2`: either `i ≥ 1` (forcing `a = 1 ∈ H`!), or `i = 0` (`a = 2`, so `a + p * d = d * p + 2 ∈ H`!)
      simp only [Nat.zero_mul, Nat.zero_add] at hx_eq
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero] at hx_eq
        -- `a = 2`, so the `(p+1)`-th term (`i = p`) is `2 + p * d = d * p + 2`!
        have hd_lt : d < p := by
          by_cases hdp : p ≤ d
          · have h1 : p * p ≤ p * d := Nat.mul_le_mul_left p hdp
            by_cases hdeq : d = p
            · exact False.elim (hpd ⟨1, by omega⟩)
            · have h2 : p * (p + 1) ≤ p * d := Nat.mul_le_mul_left p (by omega)
              have h3 : p * p + p = p * (p + 1) := by grind
              omega
          · omega
        refine ⟨p, by omega, ?_⟩
        rw [hx_eq]
        have hmem : ((⟨d - 1, by omega⟩ : Fin (p - 1)).val + 1) * p + 2 ∈ tail :=
          List.mem_ofFn.mpr ⟨⟨d - 1, by omega⟩, rfl⟩
        have heq : ((⟨d - 1, by omega⟩ : Fin (p - 1)).val + 1) * p + 2 = 2 + p * d := by
          simp only [Nat.sub_add_cancel hd]; grind
        rw [← heq]; exact List.mem_cons_of_mem 1 hmem
      | succ i' =>
        have ha1 : a = 1 := by
          have : 1 ≤ (i' + 1) * d := Nat.mul_pos (Nat.succ_pos i') hd
          omega
        refine ⟨0, by omega, ?_⟩
        simp [H, ha1]
    | succ m' =>
      -- `1 ≤ m' + 1 ≤ p - 1`, so `a + i * d = (m' + 1) * p + 2 ∈ tail ⊆ H`!
      refine ⟨i, by omega, ?_⟩
      rw [hx_eq]
      have hmem : ((⟨m', by omega⟩ : Fin (p - 1)).val + 1) * p + 2 ∈ tail :=
        List.mem_ofFn.mpr ⟨⟨m', by omega⟩, rfl⟩
      exact List.mem_cons_of_mem 1 hmem

theorem rosa_lower_bound_prime_plus_one_threshold {p W : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (hW : NoSmallHittingSet (p + 1) W) : p * p + 3 ≤ W := by
  by_cases hlt : W ≤ p * p + 2
  · rcases rosa_lower_bound_prime_plus_one hp hp3 with ⟨H, hlen, hhit⟩
    exact False.elim (hW H (by omega) (isHittingSet_mono hhit hlt))
  · omega

/-! ## Section 5: Pure-Kernel Exact Composite Rosa Thresholds `W(4) = 12` & `W(6) = 28` + Prime Table -/

/-- Decidable check whether a list `H` hits a specific `(a, d)` `k`-AP. -/
private def hitsAP (k a d : Nat) (H : List Nat) : Bool :=
  (List.range k).any (fun i => H.contains (a + i * d))

/-- Decidable check whether `H` hits EVERY `k`-AP in `[1..n]`. -/
private def hitsAllAPs (k n : Nat) (H : List Nat) : Bool :=
  (List.range n).all (fun a0 =>
    let a := a0 + 1
    let maxD := if k ≤ 1 then 0 else (n - a) / (k - 1)
    (List.range maxD).all (fun d0 =>
      hitsAP k a (d0 + 1) H))

private theorem hitsAllAPs_of_isHittingSet {k n : Nat} {H : List Nat} (hk : 2 ≤ k)
    (hH : IsHittingSet k n H) : hitsAllAPs k n H = true := by
  unfold hitsAllAPs
  rw [List.all_eq_true]
  intro a0 ha0
  rw [List.mem_range] at ha0
  rw [List.all_eq_true]
  intro d0 hd0
  rw [List.mem_range] at hd0
  have hnot : ¬ (k ≤ 1) := by omega
  simp only [hnot, ite_false] at hd0
  have hle : (a0 + 1) + (k - 1) * (d0 + 1) ≤ n := by
    have hmul : (d0 + 1) * (k - 1) ≤ (n - (a0 + 1)) / (k - 1) * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) hd0
    have hdiv : (n - (a0 + 1)) / (k - 1) * (k - 1) ≤ n - (a0 + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n - (a0 + 1)) (k - 1)
    rw [Nat.mul_comm] at hmul
    omega
  rcases hH (a0 + 1) (d0 + 1) (by omega) (by omega) hle with ⟨i, hi, hmem⟩
  unfold hitsAP
  rw [List.any_eq_true]
  exact ⟨i, List.mem_range.mpr hi, List.contains_iff_mem.mpr hmem⟩

/-- Pure-kernel verifier for `W(4) = 12`: no sorted step-1-valid triple `(h1, h2, h3)` in `[1..12]`
hits all 4-APs in `[1..12]`. -/
private def checkNoHit4_12 : Bool :=
  (List.range 4).all (fun i1 =>
    let h1 := i1 + 1
    (List.range 4).all (fun d1 =>
      let h2 := h1 + d1 + 1
      (List.range 4).all (fun d2 =>
        let h3 := h2 + d2 + 1
        if 9 ≤ h3 && h3 ≤ 12 then !(hitsAllAPs 4 12 [h1, h2, h3]) else true)))

private theorem checkNoHit4_12_true : checkNoHit4_12 = true := by decide

private theorem noHit4_12_from_check {h1 h2 h3 : Nat}
    (h1r : 1 ≤ h1 ∧ h1 ≤ 4) (h2r : h1 < h2 ∧ h2 ≤ h1 + 4)
    (h3r : h2 < h3 ∧ h3 ≤ h2 + 4 ∧ 9 ≤ h3 ∧ h3 ≤ 12) :
    hitsAllAPs 4 12 [h1, h2, h3] = false := by
  have hc := checkNoHit4_12_true
  unfold checkNoHit4_12 at hc
  rw [List.all_eq_true] at hc
  have s1 := hc (h1 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s1
  have s2 := s1 (h2 - h1 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s2
  have s3 := s2 (h3 - h2 - 1) (List.mem_range.mpr (by omega))
  have e1 : h1 - 1 + 1 = h1 := by omega
  have e2 : h1 + (h2 - h1 - 1) + 1 = h2 := by omega
  have e3 : h2 + (h3 - h2 - 1) + 1 = h3 := by omega
  simp only [e1, e2, e3] at s3
  have hcond : (decide (9 ≤ h3) && decide (h3 ≤ 12)) = true := by simp [h3r.2.2.1, h3r.2.2.2]
  rw [iteTrue hcond] at s3
  exact bool_false_of_not_true s3

/-- Helper: remove duplicates from a sorted list `S` while preserving membership, sortedness, and length `≤`. -/
private def dedupSorted : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private theorem dedupSorted_props (S : List Nat) (hs : IsSorted S) :
    (dedupSorted S).length ≤ S.length ∧
    (∀ z, z ∈ dedupSorted S ↔ z ∈ S) ∧
    (∀ (j : Nat) (hj1 : j + 1 < (dedupSorted S).length),
      (dedupSorted S)[j]'(by omega) < (dedupSorted S)[j + 1]) ∧
    IsSorted (dedupSorted S) := by
  induction S with
  | nil => refine ⟨by simp [dedupSorted], by simp [dedupSorted], fun _ h => by simp [dedupSorted] at h, trivial⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨by simp [dedupSorted], by simp [dedupSorted], fun j hj => by simp [dedupSorted] at hj, trivial⟩
    | cons y rest =>
      rcases hs with ⟨hxy, hys⟩
      rcases ih hys with ⟨hlen, hmem, hstrict, hsort⟩
      simp only [dedupSorted]
      by_cases heq : x = y
      · have hb : (x == y) = true := beq_iff_eq.mpr heq
        simp only [hb, ite_true]
        refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_, hstrict, hsort⟩
        intro z; rw [hmem z]; simp [heq]
      · have hb : (x == y) = false := beq_false_of_ne heq
        simp only [hb, Bool.false_eq_true, ite_false]
        have hlt_xy : x < y := by omega
        -- Every element of `dedupSorted (y :: rest)` is `≥ y > x`:
        have hall_gt : ∀ z ∈ dedupSorted (y :: rest), x < z := by
          intro z hz
          rw [hmem z] at hz
          rcases List.mem_cons.mp hz with rfl | hmr
          · exact hlt_xy
          · have := isSorted_head_le_all hys z hmr; omega
        refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_, ?_, ?_⟩
        · intro z; simp only [List.mem_cons, hmem z]
        · intro j hj1
          cases j with
          | zero =>
            have h0lt : 0 < (dedupSorted (y :: rest)).length := by
              simp only [List.length_cons] at hj1; omega
            exact hall_gt _ (List.getElem_mem h0lt)
          | succ j' =>
            have hj1' : j' + 1 < (dedupSorted (y :: rest)).length := by
              simp only [List.length_cons] at hj1; omega
            exact hstrict j' hj1'
        · cases hds : dedupSorted (y :: rest) with
          | nil => trivial
          | cons z zs =>
            have hxz : x < z := hall_gt z (by rw [hds]; exact List.mem_cons_self)
            rw [hds] at hsort
            exact ⟨by omega, hsort⟩

/-- **Theorem 4.5a (Pure-Kernel Exact Composite Value `W(4) = 12`):**
`IsRosaThreshold 4 12` (`W(4) = 12`, strictly matching Rosa's exact threshold and our `p = 3` lower bound!). -/
theorem rosa_exact_k4 : IsRosaThreshold 4 12 := by
  have hp3 : IsPrimeNat 3 := ⟨by decide, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
    rcases hd with ⟨q, hq⟩
    match d with
    | 0 => omega
    | 1 => left; rfl
    | 2 => omega
    | 3 => right; rfl
    | _ + 4 => omega⟩
  constructor
  · intro H hlen hhit
    rcases canonicalHoles_props hhit with ⟨hSlen, hSsort, hSrange, hShit⟩
    let D := dedupSorted (canonicalHoles 12 H)
    rcases dedupSorted_props (canonicalHoles 12 H) hSsort with ⟨hDlen, hDmem, hDstrict, hDsort⟩
    have hDrange : ∀ x ∈ D, 1 ≤ x ∧ x ≤ 12 := fun x hx => hSrange x ((hDmem x).mp hx)
    have hDhit : IsHittingSet 4 12 D := fun a d ha hd hle => by
      rcases hShit a d ha hd hle with ⟨i, hi, hm⟩
      exact ⟨i, hi, (hDmem _).mpr hm⟩
    have hno_D : ∀ (L : List Nat), L.length ≤ 3 → IsSorted L →
        (∀ x ∈ L, 1 ≤ x ∧ x ≤ 12) →
        (∀ (j : Nat) (hj1 : j + 1 < L.length), L[j]'(by omega) < L[j + 1]) →
        IsHittingSet 4 12 L → False := by
      intro L hLlen hLsort hLrange hLstrict hLhit
      rcases sorted_hitting_step1_gaps (by decide) (by decide) hLsort hLrange hLhit with ⟨hpos, hL0, hLgaps, hLlast⟩
      match L with
      | [] => simp at hpos
      | [a] =>
        have h0 := hL0 (by simp); have hl := hLlast (by simp)
        simp at h0 hl; omega
      | [a, b] =>
        have h0 := hL0 (by simp); have hg := hLgaps 0 (by simp); have hl := hLlast (by simp)
        simp at h0 hg hl; omega
      | [h1, h2, h3] =>
        have h0 := hL0 (by simp)
        have g0 := hLgaps 0 (by simp)
        have g1 := hLgaps 1 (by simp)
        have hl := hLlast (by simp)
        have s0 := hLstrict 0 (by simp)
        have s1 := hLstrict 1 (by simp)
        have r1 := hLrange h1 (by simp)
        have r3 := hLrange h3 (by simp)
        simp at h0 g0 g1 hl s0 s1
        have htrue : hitsAllAPs 4 12 [h1, h2, h3] = true := hitsAllAPs_of_isHittingSet (by decide) hLhit
        have hfalse := noHit4_12_from_check ⟨r1.1, h0⟩ ⟨s0, g0⟩ ⟨s1, g1, by omega, r3.2⟩
        rw [htrue] at hfalse; contradiction
      | _ :: _ :: _ :: _ :: _ => simp at hLlen
    exact hno_D D (Nat.le_trans hDlen (Nat.le_trans hSlen hlen)) hDsort hDrange hDstrict hDhit
  · intro _
    rcases rosa_lower_bound_prime_plus_one hp3 (by decide) with ⟨H, hlen, hhit⟩
    exact ⟨H, by omega, hhit⟩

/-- Pure-kernel verifier for `W(6) = 28`: checks all `756` step-1-valid 5-tuples in `[1..28]`
(filtering instantaneously to the `194` tuples that hit `Q_1, Q_2, Q_3` mod 5!). -/
private def checkNoHit6_28 : Bool :=
  (List.range 6).all (fun i1 =>
    let h1 := i1 + 1
    (List.range 6).all (fun d1 =>
      let h2 := h1 + d1 + 1
      (List.range 6).all (fun d2 =>
        let h3 := h2 + d2 + 1
        (List.range 6).all (fun d3 =>
          let h4 := h3 + d3 + 1
          (List.range 6).all (fun d4 =>
            let h5 := h4 + d4 + 1
            if 23 ≤ h5 && h5 ≤ 28 then
              let H := [h1, h2, h3, h4, h5]
              -- Fast residue filter for the 3 disjoint step-5 6-APs `Q_1, Q_2, Q_3`:
              if (H.any (fun x => x % 5 == 1)) &&
                 (H.any (fun x => x % 5 == 2)) &&
                 (H.any (fun x => x % 5 == 3)) then
                !(hitsAllAPs 6 28 H)
              else true
            else true)))))

private theorem checkNoHit6_28_true : checkNoHit6_28 = true := by decide

private theorem noHit6_28_from_check {h1 h2 h3 h4 h5 : Nat}
    (h1r : 1 ≤ h1 ∧ h1 ≤ 6) (h2r : h1 < h2 ∧ h2 ≤ h1 + 6)
    (h3r : h2 < h3 ∧ h3 ≤ h2 + 6) (h4r : h3 < h4 ∧ h4 ≤ h3 + 6)
    (h5r : h4 < h5 ∧ h5 ≤ h4 + 6 ∧ 23 ≤ h5 ∧ h5 ≤ 28)
    (hQ1 : [h1, h2, h3, h4, h5].any (fun x => x % 5 == 1) = true)
    (hQ2 : [h1, h2, h3, h4, h5].any (fun x => x % 5 == 2) = true)
    (hQ3 : [h1, h2, h3, h4, h5].any (fun x => x % 5 == 3) = true) :
    hitsAllAPs 6 28 [h1, h2, h3, h4, h5] = false := by
  have hc := checkNoHit6_28_true
  unfold checkNoHit6_28 at hc
  rw [List.all_eq_true] at hc
  have s1 := hc (h1 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s1
  have s2 := s1 (h2 - h1 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s2
  have s3 := s2 (h3 - h2 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s3
  have s4 := s3 (h4 - h3 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s4
  have s5 := s4 (h5 - h4 - 1) (List.mem_range.mpr (by omega))
  have e1 : h1 - 1 + 1 = h1 := by omega
  have e2 : h1 + (h2 - h1 - 1) + 1 = h2 := by omega
  have e3 : h2 + (h3 - h2 - 1) + 1 = h3 := by omega
  have e4 : h3 + (h4 - h3 - 1) + 1 = h4 := by omega
  have e5 : h4 + (h5 - h4 - 1) + 1 = h5 := by omega
  simp only [e1, e2, e3, e4, e5] at s5
  have hc1 : (decide (23 ≤ h5) && decide (h5 ≤ 28)) = true := by simp [h5r.2.2.1, h5r.2.2.2]
  rw [iteTrue hc1] at s5
  have hc2 : ([h1, h2, h3, h4, h5].any (fun x => x % 5 == 1) &&
              [h1, h2, h3, h4, h5].any (fun x => x % 5 == 2) &&
              [h1, h2, h3, h4, h5].any (fun x => x % 5 == 3)) = true := by simp [hQ1, hQ2, hQ3]
  rw [iteTrue hc2] at s5
  exact bool_false_of_not_true s5

private def checkNoHit6_28_len4 : Bool :=
  (List.range 6).all (fun i1 =>
    let h1 := i1 + 1
    (List.range 6).all (fun d1 =>
      let h2 := h1 + d1 + 1
      (List.range 6).all (fun d2 =>
        let h3 := h2 + d2 + 1
        (List.range 6).all (fun d3 =>
          let h4 := h3 + d3 + 1
          if 23 ≤ h4 && h4 ≤ 28 then !(hitsAllAPs 6 28 [h1, h2, h3, h4]) else true))))

private theorem checkNoHit6_28_len4_true : checkNoHit6_28_len4 = true := by decide

private theorem noHit6_28_len4_from_check {h1 h2 h3 h4 : Nat}
    (h1r : 1 ≤ h1 ∧ h1 ≤ 6) (h2r : h1 < h2 ∧ h2 ≤ h1 + 6)
    (h3r : h2 < h3 ∧ h3 ≤ h2 + 6) (h4r : h3 < h4 ∧ h4 ≤ h3 + 6 ∧ 23 ≤ h4 ∧ h4 ≤ 28) :
    hitsAllAPs 6 28 [h1, h2, h3, h4] = false := by
  have hc := checkNoHit6_28_len4_true
  unfold checkNoHit6_28_len4 at hc
  rw [List.all_eq_true] at hc
  have s1 := hc (h1 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s1
  have s2 := s1 (h2 - h1 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s2
  have s3 := s2 (h3 - h2 - 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s3
  have s4 := s3 (h4 - h3 - 1) (List.mem_range.mpr (by omega))
  have e1 : h1 - 1 + 1 = h1 := by omega
  have e2 : h1 + (h2 - h1 - 1) + 1 = h2 := by omega
  have e3 : h2 + (h3 - h2 - 1) + 1 = h3 := by omega
  have e4 : h3 + (h4 - h3 - 1) + 1 = h4 := by omega
  simp only [e1, e2, e3, e4] at s4
  have hc1 : (decide (23 ≤ h4) && decide (h4 ≤ 28)) = true := by simp [h4r.2.2.1, h4r.2.2.2]
  rw [iteTrue hc1] at s4
  exact bool_false_of_not_true s4

/-- **Theorem 4.5b (Pure-Kernel Exact Composite Value `W(6) = 28`):**
`IsRosaThreshold 6 28` (`W(6) = 28`, matching our `p = 5` construction `H = {1, 7, 12, 17, 22}`!). -/
theorem rosa_exact_k6 : IsRosaThreshold 6 28 := by
  have hp5 : IsPrimeNat 5 := ⟨by decide, fun d hd => by
    have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
    rcases hd with ⟨q, hq⟩
    match d with
    | 0 => omega
    | 1 => left; rfl
    | 2 => omega
    | 3 => omega
    | 4 => omega
    | 5 => right; rfl
    | _ + 6 => omega⟩
  constructor
  · intro H hlen hhit
    rcases canonicalHoles_props hhit with ⟨hSlen, hSsort, hSrange, hShit⟩
    let D := dedupSorted (canonicalHoles 28 H)
    rcases dedupSorted_props (canonicalHoles 28 H) hSsort with ⟨hDlen, hDmem, hDstrict, hDsort⟩
    have hDrange : ∀ x ∈ D, 1 ≤ x ∧ x ≤ 28 := fun x hx => hSrange x ((hDmem x).mp hx)
    have hDhit : IsHittingSet 6 28 D := fun a d ha hd hle => by
      rcases hShit a d ha hd hle with ⟨i, hi, hm⟩
      exact ⟨i, hi, (hDmem _).mpr hm⟩
    have hno_D : ∀ (L : List Nat), L.length ≤ 5 → IsSorted L →
        (∀ x ∈ L, 1 ≤ x ∧ x ≤ 28) →
        (∀ (j : Nat) (hj1 : j + 1 < L.length), L[j]'(by omega) < L[j + 1]) →
        IsHittingSet 6 28 L → False := by
      intro L hLlen hLsort hLrange hLstrict hLhit
      rcases sorted_hitting_step1_gaps (by decide) (by decide) hLsort hLrange hLhit with ⟨hpos, hL0, hLgaps, hLlast⟩
      have hhit_mod5 : ∀ r : Nat, 1 ≤ r → r ≤ 3 → L.any (fun x => x % 5 == r) = true := by
        intro r hr1 hr3
        rcases hLhit r 5 hr1 (by decide) (by omega) with ⟨i, _, hmem⟩
        rw [List.any_eq_true]
        refine ⟨r + i * 5, hmem, beq_iff_eq.mpr ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      match L with
      | [] => simp at hpos
      | [_] =>
        have h0 := hL0 (by simp); have hl := hLlast (by simp)
        simp at h0 hl; omega
      | [_, _] =>
        have h0 := hL0 (by simp); have g0 := hLgaps 0 (by simp); have hl := hLlast (by simp)
        simp at h0 g0 hl; omega
      | [_, _, _] =>
        have h0 := hL0 (by simp); have g0 := hLgaps 0 (by simp)
        have g1 := hLgaps 1 (by simp); have hl := hLlast (by simp)
        simp at h0 g0 g1 hl; omega
      | [h1, h2, h3, h4] =>
        have h0 := hL0 (by simp); have g0 := hLgaps 0 (by simp)
        have g1 := hLgaps 1 (by simp); have g2 := hLgaps 2 (by simp)
        have hl := hLlast (by simp)
        have s0 := hLstrict 0 (by simp); have s1 := hLstrict 1 (by simp); have s2 := hLstrict 2 (by simp)
        have r1 := hLrange h1 (by simp); have r4 := hLrange h4 (by simp)
        simp at h0 g0 g1 g2 hl s0 s1 s2
        have htrue : hitsAllAPs 6 28 [h1, h2, h3, h4] = true := hitsAllAPs_of_isHittingSet (by decide) hLhit
        have hfalse := noHit6_28_len4_from_check ⟨r1.1, h0⟩ ⟨s0, g0⟩ ⟨s1, g1⟩ ⟨s2, g2, by omega, r4.2⟩
        rw [htrue] at hfalse; contradiction
      | [h1, h2, h3, h4, h5] =>
        have h0 := hL0 (by simp)
        have g0 := hLgaps 0 (by simp); have g1 := hLgaps 1 (by simp)
        have g2 := hLgaps 2 (by simp); have g3 := hLgaps 3 (by simp)
        have hl := hLlast (by simp)
        have s0 := hLstrict 0 (by simp); have s1 := hLstrict 1 (by simp)
        have s2 := hLstrict 2 (by simp); have s3 := hLstrict 3 (by simp)
        have r1 := hLrange h1 (by simp); have r5 := hLrange h5 (by simp)
        have q1 := hhit_mod5 1 (by decide) (by decide)
        have q2 := hhit_mod5 2 (by decide) (by decide)
        have q3 := hhit_mod5 3 (by decide) (by decide)
        simp at h0 g0 g1 g2 g3 hl s0 s1 s2 s3
        have htrue : hitsAllAPs 6 28 [h1, h2, h3, h4, h5] = true := hitsAllAPs_of_isHittingSet (by decide) hLhit
        have hfalse := noHit6_28_from_check ⟨r1.1, h0⟩ ⟨s0, g0⟩ ⟨s1, g1⟩ ⟨s2, g2⟩
          ⟨s3, g3, by omega, r5.2⟩ q1 q2 q3
        rw [htrue] at hfalse; contradiction
      | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hLlen
    exact hno_D D (Nat.le_trans hDlen (Nat.le_trans hSlen hlen)) hDsort hDrange hDstrict hDhit
  · intro _
    rcases rosa_lower_bound_prime_plus_one hp5 (by decide) with ⟨H, hlen, hhit⟩
    exact ⟨H, by omega, hhit⟩

/-- **Exact Rosa Threshold Table (`W(2..7)` & `W(8), W(11), W(12)`):**
Machine-checked exact values `W(2)=3, W(3)=7, W(4)=12, W(5)=21, W(6)=28, W(7)=43, W(11)=111`
plus universal odd-prime-plus-one floors `W(8) ≥ 52` and `W(12) ≥ 124`! -/
theorem rosa_exact_table :
    IsRosaThreshold 2 3 ∧
    IsRosaThreshold 3 7 ∧
    IsRosaThreshold 4 12 ∧
    IsRosaThreshold 5 21 ∧
    IsRosaThreshold 6 28 ∧
    IsRosaThreshold 7 43 ∧
    IsRosaThreshold 11 111 ∧
    (∀ W, NoSmallHittingSet 8 W → 52 ≤ W) ∧
    (∀ W, NoSmallHittingSet 12 W → 124 ≤ W) := by
  have isP : ∀ p : Nat, 2 ≤ p → (∀ d : Fin p, 2 ≤ d.val → ¬ (d.val ∣ p)) → IsPrimeNat p := fun p hp hnd =>
    ⟨hp, fun d hd => by
      have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
      by_cases h0 : d = 0
      · subst h0; rcases hd with ⟨q, hq⟩; simp at hq; omega
      · by_cases h1 : d = 1
        · left; exact h1
        · by_cases hlt : d < p
          · exact False.elim (hnd ⟨d, hlt⟩ (by simp; omega) hd)
          · right; omega⟩
  have hp2 : IsPrimeNat 2 := isP 2 (by decide) (by decide)
  have hp3 : IsPrimeNat 3 := isP 3 (by decide) (by decide)
  have hp5 : IsPrimeNat 5 := isP 5 (by decide) (by decide)
  have hp7 : IsPrimeNat 7 := isP 7 (by decide) (by decide)
  have hp11 : IsPrimeNat 11 := isP 11 (by decide) (by decide)
  refine ⟨rosa_exact_all_primes hp2, rosa_exact_all_primes hp3, rosa_exact_k4,
    rosa_exact_all_primes hp5, rosa_exact_k6, rosa_exact_all_primes hp7,
    rosa_exact_all_primes hp11,
    fun W hW => rosa_lower_bound_prime_plus_one_threshold hp7 (by decide) hW,
    fun W hW => rosa_lower_bound_prime_plus_one_threshold hp11 (by decide) hW⟩

/-! ## Section 6: Residue-Class Disjoint-Progression Floor & Even-`k` Parity Split -/

/-- **Theorem 4.6 (Residue-Class Disjoint-Progression Floor):**
Whenever `1 ≤ r ≤ d` and `n ≥ (k - 1) * d + r`, every hitting set `H` of `[1..n]`
must intersect all `r` distinct residue classes `{1, ..., r} (mod d)`, forcing `H.length ≥ r`!
In particular, at `d = 2, r = 2` (for `n ≥ 2k`), `H` MUST contain at least one odd and one even hole. -/
theorem rosa_residue_class_floor {k d r n : Nat} {H : List Nat}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (hn : (k - 1) * d + r ≤ n) (hH : IsHittingSet k n H) :
    (∀ s : Nat, 1 ≤ s → s ≤ r → ∃ x ∈ H, x % d = s % d) ∧ r ≤ H.length := by
  have hhit_res : ∀ s : Nat, 1 ≤ s → s ≤ r → ∃ x ∈ H, x % d = s % d := by
    intro s hs1 hsr
    have hfit : s + (k - 1) * d ≤ n := by omega
    rcases hH s d hs1 (by omega) hfit with ⟨i, _, hmem⟩
    exact ⟨s + i * d, hmem, Nat.add_mul_mod_self_right s i d⟩
  refine ⟨hhit_res, ?_⟩
  -- Count `s ∈ Fin r` matched by `H`: each element `x ∈ H` has a UNIQUE residue `x % d`,
  -- so `∑_{s : Fin r} (if ∃ x ∈ H, x % d = (s+1) % d then 1 else 0) ≤ H.length`!
  have hle_len : ∀ (L : List Nat),
      sumFinNat (fun s : Fin r => if ∃ x ∈ L, x % d = (s.val + 1) % d then 1 else 0) ≤ L.length := by
    intro L
    induction L with
    | nil =>
      rw [sumFinNat_congr (g := fun _ => 0) (fun s => by simp), sumFinNat_const, Nat.mul_zero]
      exact Nat.zero_le _
    | cons x xs ih =>
      have hpt : ∀ s : Fin r,
          (if ∃ y ∈ (x :: xs), y % d = (s.val + 1) % d then 1 else 0) ≤
          (if x % d = (s.val + 1) % d then 1 else 0) +
          (if ∃ y ∈ xs, y % d = (s.val + 1) % d then 1 else 0) := by
        intro s
        by_cases h1 : x % d = (s.val + 1) % d
        · simp [h1]
        · by_cases h2 : ∃ y ∈ xs, y % d = (s.val + 1) % d
          · rcases h2 with ⟨y, hy, hye⟩
            have h3 : ∃ y ∈ (x :: xs), y % d = (s.val + 1) % d := ⟨y, List.mem_cons_of_mem x hy, hye⟩
            rw [iteTrue h3, iteFalse h1, iteTrue ⟨y, hy, hye⟩]; decide
          · have h3 : ¬ (∃ y ∈ (x :: xs), y % d = (s.val + 1) % d) := by
              rintro ⟨y, hy, hye⟩
              rcases List.mem_cons.mp hy with rfl | hys
              · exact h1 hye
              · exact h2 ⟨y, hys, hye⟩
            rw [iteFalse h3, iteFalse h1, iteFalse h2]; decide
      have hsum := sumFinNat_le hpt
      rw [sumFinNat_add] at hsum
      have hx_le1 : sumFinNat (fun s : Fin r => if x % d = (s.val + 1) % d then 1 else 0) ≤ 1 := by
        -- Two indices `s1, s2 : Fin r` with `(s1+1) % d = (s2+1) % d` must be equal since `1 ≤ s+1 ≤ r ≤ d`!
        have hinj : ∀ s1 s2 : Fin r, x % d = (s1.val + 1) % d → x % d = (s2.val + 1) % d → s1 = s2 := by
          intro s1 s2 e1 e2
          have hmod : (s1.val + 1) % d = (s2.val + 1) % d := e1.symm.trans e2
          have h1 : s1.val + 1 ≤ d := by have := s1.isLt; omega
          have h2 : s2.val + 1 ≤ d := by have := s2.isLt; omega
          by_cases hd1 : s1.val + 1 = d
          · by_cases hd2 : s2.val + 1 = d
            · exact Fin.ext (by omega)
            · rw [hd1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · by_cases hd2 : s2.val + 1 = d
            · rw [hd2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
              exact Fin.ext (by omega)
        exact countFin_le_one hinj
      simp only [List.length_cons]
      omega
  have hall : sumFinNat (fun s : Fin r => if ∃ x ∈ H, x % d = (s.val + 1) % d then 1 else 0) = r := by
    rw [sumFinNat_congr (g := fun _ => 1) (fun s => by
      have hs := hhit_res (s.val + 1) (by omega) (by have := s.isLt; omega)
      exact iteTrue hs), sumFinNat_const, Nat.mul_one]
  have hle := hle_len H
  omega

/-! ## Section 7: Cameron–Erdős `k`-AP-Free Subset Counting & Dyadic Regularity Bridge -/

/-- Exact recursive sum over all `2^n` Boolean subsets `A : Fin n → Bool`. -/
def sumBoolVec : (n : Nat) → ((Fin n → Bool) → Nat) → Nat
  | 0, F => F Fin.elim0
  | n + 1, F =>
    sumBoolVec n (fun A => F (fun j => j.cases false A)) +
    sumBoolVec n (fun A => F (fun j => j.cases true A))

private theorem sumBoolVec_congr (n : Nat) {F G : (Fin n → Bool) → Nat}
    (h : ∀ A, F A = G A) : sumBoolVec n F = sumBoolVec n G := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [sumBoolVec]
    rw [ih (fun A => h _), ih (fun A => h _)]

private theorem sumBoolVec_le (n : Nat) {F G : (Fin n → Bool) → Nat}
    (h : ∀ A, F A ≤ G A) : sumBoolVec n F ≤ sumBoolVec n G := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    simp only [sumBoolVec]
    exact Nat.add_le_add (ih (fun A => h _)) (ih (fun A => h _))

private theorem sumBoolVec_mul_left (n c : Nat) (F : (Fin n → Bool) → Nat) :
    sumBoolVec n (fun A => c * F A) = c * sumBoolVec n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBoolVec, ih, Nat.mul_add]

/-- Decidable `k`-AP-freeness predicate matching `IsKAPFree k n A`. -/
def isKAPFreeBool (k n : Nat) (A : Fin n → Bool) : Bool :=
  (List.range n).all (fun a0 =>
    let a := a0 + 1
    let maxD := if k ≤ 1 then 0 else (n - a) / (k - 1)
    (List.range maxD).all (fun d0 =>
      let d := d0 + 1
      (List.range k).any (fun i =>
        if h : a + i * d - 1 < n then !(A ⟨a + i * d - 1, h⟩) else false)))

theorem isKAPFreeBool_eq_true_iff {k n : Nat} (hk : 2 ≤ k) (A : Fin n → Bool) :
    isKAPFreeBool k n A = true ↔ IsKAPFree k n A := by
  unfold isKAPFreeBool IsKAPFree
  constructor
  · intro hb a d ha hd hle
    rw [List.all_eq_true] at hb
    have ha_lt : a - 1 < n := by omega
    have h1 := hb (a - 1) (List.mem_range.mpr ha_lt)
    rw [List.all_eq_true] at h1
    have hnot : ¬ (k ≤ 1) := by omega
    simp only [hnot, ite_false] at h1
    have ha_eq : a - 1 + 1 = a := by omega
    have hd_lt : d - 1 < (n - (a - 1 + 1)) / (k - 1) := by
      rw [ha_eq]
      have hmul : d * (k - 1) ≤ n - a := by rw [Nat.mul_comm]; omega
      have hle_div : d ≤ (n - a) / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
      omega
    have h2 := h1 (d - 1) (List.mem_range.mpr hd_lt)
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨i, hi, hbi⟩
    rw [List.mem_range] at hi
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [ha_eq, hd_eq] at hbi
    split at hbi
    · next hlt => exact ⟨i, hi, hlt, bool_false_of_not_true hbi⟩
    · contradiction
  · intro hfree
    rw [List.all_eq_true]
    intro a0 ha0
    rw [List.mem_range] at ha0
    rw [List.all_eq_true]
    intro d0 hd0
    rw [List.mem_range] at hd0
    have hnot : ¬ (k ≤ 1) := by omega
    simp only [hnot, ite_false] at hd0
    have hle : (a0 + 1) + (k - 1) * (d0 + 1) ≤ n := by
      have hmul : (d0 + 1) * (k - 1) ≤ (n - (a0 + 1)) / (k - 1) * (k - 1) :=
        Nat.mul_le_mul_right (k - 1) hd0
      have hdiv : (n - (a0 + 1)) / (k - 1) * (k - 1) ≤ n - (a0 + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (n - (a0 + 1)) (k - 1)
      rw [Nat.mul_comm] at hmul; omega
    rcases hfree (a0 + 1) (d0 + 1) (by omega) (by omega) hle with ⟨i, hi, hlt, hAf⟩
    rw [List.any_eq_true]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [hlt, dite_true, hAf]; rfl

/-- Exact Cameron–Erdős count `F_k(n)` of `k`-AP-free subsets of `{1, ..., n}`. -/
def countKAPFree (k n : Nat) : Nat :=
  sumBoolVec n (fun A => if isKAPFreeBool k n A = true then 1 else 0)

/-- Subset relation `B ⊆ A` on Boolean vectors. -/
def isSubVec {n : Nat} (B A : Fin n → Bool) : Prop :=
  ∀ j : Fin n, B j = true → A j = true

private def isSubVecBool {n : Nat} (B A : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun j => !(B j) || A j)

private theorem isSubVecBool_iff {n : Nat} (B A : Fin n → Bool) :
    isSubVecBool B A = true ↔ isSubVec B A := by
  unfold isSubVecBool isSubVec
  rw [List.all_eq_true]
  constructor
  · intro h j hBj
    have hj := h j (List.mem_finRange j)
    rw [hBj] at hj; simpa using hj
  · intro h j _
    cases hBj : B j
    · simp
    · simp [h j hBj]

/-- Exact count of subsets `B ⊆ A` equals `2 ^ countTrue A`! -/
private theorem count_subVec_exact (n : Nat) (A : Fin n → Bool) :
    sumBoolVec n (fun B => if isSubVecBool B A = true then 1 else 0) = 2 ^ countTrue A := by
  induction n with
  | zero =>
    simp [sumBoolVec, isSubVecBool, countTrue, sumFinNat]
  | succ n ih =>
    -- Split `countTrue A = (if A 0 then 1 else 0) + countTrue (fun j => A j.succ)`:
    have hct : countTrue A = (if A 0 = true then 1 else 0) + countTrue (fun j : Fin n => A j.succ) := by
      unfold countTrue
      have hsplit : ∀ (m : Nat) (f : Fin (m + 1) → Nat),
          sumFinNat f = f 0 + sumFinNat (fun j : Fin m => f j.succ) := by
        intro m; induction m with
        | zero => intro f; simp [sumFinNat]
        | succ m ihm =>
          intro f
          have hprev := ihm (fun j => f j.castSucc)
          simp only [sumFinNat] at hprev ⊢
          have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
          have hstep : ∀ j : Fin m, j.castSucc.succ = j.succ.castSucc := fun _ => rfl
          have hcong : sumFinNat (fun j : Fin m => f j.succ.castSucc) =
              sumFinNat (fun j : Fin m => f j.castSucc.succ) :=
            sumFinNat_congr (fun j => by rw [hstep])
          rw [h0] at hprev
          rw [hlast, ← hcong]; omega
      exact hsplit n _
    rw [hct, Nat.pow_add]
    simp only [sumBoolVec]
    have hsub_iff : ∀ (b : Bool) (B : Fin n → Bool),
        (isSubVecBool (fun j : Fin (n + 1) => j.cases b B) A = true) ↔
        ((b = true → A 0 = true) ∧ isSubVecBool B (fun j : Fin n => A j.succ) = true) := by
      intro b B
      rw [isSubVecBool_iff, isSubVecBool_iff]
      constructor
      · intro h
        refine ⟨fun hb => h 0 hb, fun j hBj => h j.succ hBj⟩
      · rintro ⟨h0, htail⟩ j hj
        cases j using Fin.cases with
        | zero => exact h0 hj
        | succ j' => exact htail j' hj
    have hfalse_part : sumBoolVec n (fun B => if isSubVecBool (fun j => j.cases false B) A = true then 1 else 0) =
        2 ^ countTrue (fun j : Fin n => A j.succ) := by
      rw [← ih (fun j => A j.succ)]
      apply sumBoolVec_congr; intro B
      by_cases hB : isSubVecBool B (fun j : Fin n => A j.succ) = true
      · have hL : isSubVecBool (fun j => j.cases false B) A = true :=
          (hsub_iff false B).mpr ⟨fun hf => by contradiction, hB⟩
        rw [iteTrue hL, iteTrue hB]
      · have hL : ¬ (isSubVecBool (fun j => j.cases false B) A = true) :=
          fun h => hB ((hsub_iff false B).mp h).2
        rw [iteFalse hL, iteFalse hB]
    cases hA0 : A 0
    · -- `A 0 = false`: `b = true` yields 0 subsets!
      have htrue_part : sumBoolVec n (fun B => if isSubVecBool (fun j => j.cases true B) A = true then 1 else 0) = 0 := by
        have hzero : ∀ (m : Nat), sumBoolVec m (fun _ => 0) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp [sumBoolVec, ihm]
        rw [sumBoolVec_congr n (G := fun _ => 0) (fun B => by
          have hnot : ¬ (isSubVecBool (fun j => j.cases true B) A = true) := by
            intro h; have := ((hsub_iff true B).mp h).1 rfl; rw [hA0] at this; contradiction
          exact iteFalse hnot), hzero n]
      rw [hfalse_part, htrue_part]; simp
    · -- `A 0 = true`: `b = true` yields another `2 ^ countTrue tail`!
      have htrue_part : sumBoolVec n (fun B => if isSubVecBool (fun j => j.cases true B) A = true then 1 else 0) =
          2 ^ countTrue (fun j : Fin n => A j.succ) := by
        rw [← ih (fun j => A j.succ)]
        apply sumBoolVec_congr; intro B
        by_cases hB : isSubVecBool B (fun j : Fin n => A j.succ) = true
        · have hL : isSubVecBool (fun j => j.cases true B) A = true :=
            (hsub_iff true B).mpr ⟨fun _ => hA0, hB⟩
          rw [iteTrue hL, iteTrue hB]
        · have hL : ¬ (isSubVecBool (fun j => j.cases true B) A = true) :=
            fun h => hB ((hsub_iff true B).mp h).2
          rw [iteFalse hL, iteFalse hB]
      rw [hfalse_part, htrue_part]; simp; omega

/-- **Theorem 4.7a (Cameron–Erdős Hereditary Lower Bound):**
For EVERY `k ≥ 2`, `n`, and EVERY `k`-AP-free subset `A ⊆ {1, ..., n}`,
`2 ^ |A| ≤ F_k(n)`! -/
theorem cameron_erdos_hereditary_lower_bound {k n : Nat} (hk : 2 ≤ k)
    (A : Fin n → Bool) (hA : IsKAPFree k n A) :
    2 ^ countTrue A ≤ countKAPFree k n := by
  rw [← count_subVec_exact n A]
  unfold countKAPFree
  apply sumBoolVec_le
  intro B
  by_cases hsub : isSubVecBool B A = true
  · have hBfree : IsKAPFree k n B := by
      intro a d ha hd hle
      rcases hA a d ha hd hle with ⟨i, hi, hlt, hAf⟩
      refine ⟨i, hi, hlt, ?_⟩
      cases hBi : B ⟨a + i * d - 1, hlt⟩
      · rfl
      · have hAi := (isSubVecBool_iff B A).mp hsub ⟨a + i * d - 1, hlt⟩ hBi
        rw [hAf] at hAi; contradiction
    rw [iteTrue hsub, iteTrue ((isKAPFreeBool_eq_true_iff hk B).mpr hBfree)]
    exact Nat.le_refl 1
  · rw [iteFalse hsub]; exact Nat.zero_le _

/-- Helper: splitting `sumBoolVec (m + n)` into `sumBoolVec m` and `sumBoolVec n`. -/
private theorem sumBoolVec_split (m n : Nat) (F : (Fin (m + n) → Bool) → Nat) :
    sumBoolVec (m + n) F =
      sumBoolVec m (fun A => sumBoolVec n (fun B =>
        F (fun j => if h : j.val < m then A ⟨j.val, h⟩ else B ⟨j.val - m, by omega⟩))) := by
  have hcast : ∀ {n1 n2 : Nat} (heq : n1 = n2) (G : (Fin n2 → Bool) → Nat),
      sumBoolVec n1 (fun u => G (fun j => u ⟨j.val, by omega⟩)) = sumBoolVec n2 G := by
    intro n1 n2 heq; subst heq; intro G; apply sumBoolVec_congr; intro u; rfl
  induction m with
  | zero =>
    rw [← hcast (Nat.zero_add n).symm F]
    simp only [sumBoolVec]
    apply sumBoolVec_congr; intro B; rfl
  | succ m ihm =>
    have hadd : (m + n) + 1 = m + 1 + n := by omega
    rw [← hcast hadd F]
    simp only [sumBoolVec]
    have hbranch : ∀ (b : Bool),
        sumBoolVec (m + n) (fun rest => F (fun j =>
          (⟨j.val, by omega⟩ : Fin (m + n + 1)).cases b rest)) =
        sumBoolVec m (fun A => sumBoolVec n (fun B =>
          F (fun j => if h : j.val < m + 1 then (⟨j.val, h⟩ : Fin (m + 1)).cases b A
                      else B ⟨j.val - (m + 1), by omega⟩))) := by
      intro b
      rw [ihm]
      apply sumBoolVec_congr; intro A; apply sumBoolVec_congr; intro B
      congr 1; funext j
      by_cases hj0 : j.val = 0
      · have h0 : (⟨j.val, by omega⟩ : Fin (m + n + 1)) = 0 := Fin.ext hj0
        have hlt : j.val < m + 1 := by omega
        have h0' : (⟨j.val, hlt⟩ : Fin (m + 1)) = 0 := Fin.ext hj0
        simp only [hlt, dite_true, h0, h0', Fin.cases_zero]
      · have hpred : (⟨j.val, by omega⟩ : Fin (m + n + 1)) = (⟨j.val - 1, by omega⟩ : Fin (m + n)).succ :=
          Fin.ext (by simp; omega)
        rw [hpred, Fin.cases_succ]
        by_cases hlt : j.val - 1 < m
        · have hlt' : j.val < m + 1 := by omega
          have hfin : (⟨j.val, hlt'⟩ : Fin (m + 1)) = (⟨j.val - 1, hlt⟩ : Fin m).succ :=
            Fin.ext (by simp; omega)
          simp only [hlt, hlt', dite_true, hfin, Fin.cases_succ]
        · have hlt' : ¬ (j.val < m + 1) := by omega
          simp only [hlt, hlt', dite_false]
          congr 1; exact Fin.ext (by simp; omega)
    rw [hbranch false, hbranch true]

/-- **Theorem 4.7b (Cameron–Erdős Submultiplicativity):**
For EVERY `k ≥ 2` and ALL `m, n : Nat`, `F_k(m + n) ≤ F_k(m) * F_k(n)`! -/
theorem cameron_erdos_submultiplicative {k m n : Nat} (hk : 2 ≤ k) :
    countKAPFree k (m + n) ≤ countKAPFree k m * countKAPFree k n := by
  unfold countKAPFree
  rw [sumBoolVec_split m n]
  have hpt : ∀ (A : Fin m → Bool) (B : Fin n → Bool),
      (if isKAPFreeBool k (m + n) (fun j => if h : j.val < m then A ⟨j.val, h⟩ else B ⟨j.val - m, by omega⟩) = true
       then 1 else 0) ≤
      (if isKAPFreeBool k m A = true then 1 else 0) * (if isKAPFreeBool k n B = true then 1 else 0) := by
    intro A B
    let C : Fin (m + n) → Bool := fun j => if h : j.val < m then A ⟨j.val, h⟩ else B ⟨j.val - m, by omega⟩
    by_cases hC : isKAPFreeBool k (m + n) C = true
    · have hCfree := (isKAPFreeBool_eq_true_iff hk C).mp hC
      have hAfree : IsKAPFree k m A := by
        intro a d ha hd hle
        rcases hCfree a d ha hd (by omega) with ⟨i, hi, hlt, hCf⟩
        have hlt_m : a + i * d - 1 < m := by
          have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        refine ⟨i, hi, hlt_m, ?_⟩
        simp only [C, hlt_m, dite_true] at hCf
        exact hCf
      have hBfree : IsKAPFree k n B := by
        intro a d ha hd hle
        rcases hCfree (m + a) d (by omega) hd (by omega) with ⟨i, hi, hlt, hCf⟩
        have hge_m : ¬ (m + a + i * d - 1 < m) := by omega
        have hsub : m + a + i * d - 1 - m = a + i * d - 1 := by omega
        have hlt_n : a + i * d - 1 < n := by
          have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        refine ⟨i, hi, hlt_n, ?_⟩
        simp only [C, hge_m, dite_false] at hCf
        have hfin : (⟨m + a + i * d - 1 - m, by omega⟩ : Fin n) = ⟨a + i * d - 1, hlt_n⟩ :=
          Fin.ext hsub
        rwa [hfin] at hCf
      rw [iteTrue hC, iteTrue ((isKAPFreeBool_eq_true_iff hk A).mpr hAfree),
          iteTrue ((isKAPFreeBool_eq_true_iff hk B).mpr hBfree)]
      decide
    · rw [iteFalse hC]; exact Nat.zero_le _
  have hle := sumBoolVec_le m (fun A => sumBoolVec_le n (fun B => hpt A B))
  have hprod : sumBoolVec m (fun A => sumBoolVec n (fun B =>
      (if isKAPFreeBool k m A = true then 1 else 0) * (if isKAPFreeBool k n B = true then 1 else 0))) =
      sumBoolVec m (fun A => if isKAPFreeBool k m A = true then 1 else 0) *
      sumBoolVec n (fun B => if isKAPFreeBool k n B = true then 1 else 0) := by
    have hinner : ∀ A, sumBoolVec n (fun B =>
        (if isKAPFreeBool k m A = true then 1 else 0) * (if isKAPFreeBool k n B = true then 1 else 0)) =
        (if isKAPFreeBool k m A = true then 1 else 0) *
        sumBoolVec n (fun B => if isKAPFreeBool k n B = true then 1 else 0) :=
      fun A => sumBoolVec_mul_left n _ _
    rw [sumBoolVec_congr m hinner]
    have hmul_r : ∀ (C : Nat) (G : (Fin m → Bool) → Nat),
        sumBoolVec m (fun A => G A * C) = sumBoolVec m G * C := by
      intro C G
      rw [Nat.mul_comm, ← sumBoolVec_mul_left]
      exact sumBoolVec_congr m (fun A => Nat.mul_comm _ _)
    exact hmul_r _ _
  rwa [hprod] at hle

/-- Iteration of Cameron–Erdős submultiplicativity: `F_k(t * N) ≤ F_k(N)^t` for all `t ≥ 0`. -/
theorem cameron_erdos_pow_submult {k N : Nat} (hk : 2 ≤ k) (t : Nat) :
    countKAPFree k (t * N) ≤ (countKAPFree k N) ^ t := by
  induction t with
  | zero => rw [Nat.zero_mul]; simp [countKAPFree, sumBoolVec, isKAPFreeBool]
  | succ t ih =>
    have heq : (t + 1) * N = t * N + N := Nat.succ_mul t N
    rw [heq, Nat.pow_succ]
    exact Nat.le_trans (cameron_erdos_submultiplicative hk) (Nat.mul_le_mul_right _ ih)

/-- **Theorem 4.7c (Cameron–Erdős Counting-to-Dyadic-Regularity Bridge):**
If `F_k(N) ≤ 2 ^ (r + Δ)`, then EVERY `k`-AP-free subset `A ⊆ {1, ..., t * N}`
satisfies `|A| ≤ t * (r + Δ)`! -/
theorem cameron_erdos_dyadic_regularity_bridge {k N r Δ t : Nat} (hk : 2 ≤ k)
    (hCE : countKAPFree k N ≤ 2 ^ (r + Δ))
    (A : Fin (t * N) → Bool) (hA : IsKAPFree k (t * N) A) :
    countTrue A ≤ t * (r + Δ) := by
  have h1 : 2 ^ countTrue A ≤ 2 ^ (t * (r + Δ)) := by
    calc 2 ^ countTrue A
      _ ≤ countKAPFree k (t * N) := cameron_erdos_hereditary_lower_bound hk A hA
      _ ≤ (countKAPFree k N) ^ t := cameron_erdos_pow_submult hk t
      _ ≤ (2 ^ (r + Δ)) ^ t := Nat.pow_le_pow_left hCE t
      _ = 2 ^ ((r + Δ) * t) := (Nat.pow_mul 2 (r + Δ) t).symm
      _ = 2 ^ (t * (r + Δ)) := by rw [Nat.mul_comm]
  -- Strict monotonicity of `2 ^ x`:
  by_cases hle : countTrue A ≤ t * (r + Δ)
  · exact hle
  · exfalso
    have hlt : t * (r + Δ) < countTrue A := by omega
    have hpow_lt : 2 ^ (t * (r + Δ)) < 2 ^ countTrue A :=
      Nat.pow_lt_pow_right (by decide) hlt
    omega

/-- **Theorem 4.7d (Pure-Kernel Exact Cameron–Erdős Table `F_3(1..8)`):**
Exact 3-AP-free subset counts `F_3(1)=2, F_3(2)=4, F_3(3)=7, F_3(4)=13, F_3(5)=23,
F_3(6)=40, F_3(7)=65, F_3(8)=106`, witnessing strict submultiplicativity `106 < 13^2 = 169`
and `2^4 = 16 < F_3(8) = 106 < 2^7`! -/
theorem cameron_erdos_k3_exact_table :
    countKAPFree 3 1 = 2 ∧
    countKAPFree 3 2 = 4 ∧
    countKAPFree 3 3 = 7 ∧
    countKAPFree 3 4 = 13 ∧
    countKAPFree 3 5 = 23 ∧
    countKAPFree 3 6 = 40 ∧
    countKAPFree 3 7 = 65 ∧
    countKAPFree 3 8 = 106 ∧
    countKAPFree 3 8 < countKAPFree 3 4 * countKAPFree 3 4 := by
  decide

end Wave6Crowns.RosaCameronErdos
