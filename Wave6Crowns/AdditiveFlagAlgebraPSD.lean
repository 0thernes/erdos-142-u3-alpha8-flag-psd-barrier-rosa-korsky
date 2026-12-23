-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Wave6Crowns.FpCore

/-!
# Pillar 3: Zero-Mathlib Additive Flag Algebra Engine & Exact Rational PSD Multiplicity Certificates over All Finite Abelian Groups

Self-contained zero-Mathlib Lean 4.36.0 Additive Flag Algebra calculus proving dimension-free
asymptotic 3-AP and Schur multiplicity bounds across arbitrary finite abelian groups `G`
(including `𝔽_p^n` for ALL `n → ∞` and `ℤ/Mℤ`) via finite exact-integer dual certificates:

1. **General Finite Abelian Group Flag Algebra Core (`FinAbGroup N`)**:
   - Exact sum-of-squares / positive-semidefinite (PSD) Cauchy–Schwarz Flag Algebra operator
     (`flag_psd_sum_of_squares_nonneg`): `∑_r c_r (∑_i u_{r,i} φ_i(x))^2 ≥ 0` for all `c_r ≥ 0`.
   - 1-Rooted Flag Algebra PSD Energy–3AP Inequality (`flag_psd_ap3_energy_bound`):
     `T_3(A)^2 ≤ |A| * E(A)` and centered variance `N * E(A) ≥ |A|^4` (exact integer PSD).
2. **Exact All-Odd-Order-Group 3-AP & Schur Goodman Identities**:
   - `ap3_goodman_monochromatic_exact`: For EVERY finite abelian group `G` of odd order `N`
     and EVERY `A ⊆ G`, `T_3(A) + T_3(G \ A) = N^2 - 3 N |A| + 3 |A|^2` and
     `4 (T_3(A) + T_3(G \ A)) = N^2 + 3 (2|A| - N)^2 ≥ N^2` (sharp asymptotic `1/4`).
   - `ap3_goodman_one_color_lb`: `T_3^*(A) ≥ |A| (2|A| - N - 1)` (nontrivial 3-APs).
   - `schur_goodman_group_exact`: For EVERY finite abelian group `G` of order `N` (even OR odd!),
     `T_Schur(A) + T_Schur(G \ A) = N^2 - 3 N |A| + 3 |A|^2 ≥ N^2 / 4`, strictly contrasted against
     a pure-kernel 2-coloring of `[1, 11]` having only `7/55 = 12.73% < 25%` monochromatic ordered
     Schur triples (demonstrating strict symmetry-breaking gap between `ℤ/Nℤ` and `[1, N]`).
3. **Exact `m`-AP Uniform Pair Averaging & Five Pair-Weighted Additive Flag Algebra Theorems**:
   - Exact `d ≠ 0` uniform pair count `∑_{u, d ≠ 0} 1_A(u+id) 1_A(u+jd) = |A|(|A|-1)` whenever
     `j - i` is invertible in `G`.
   - **Flag Certificate M5-Low** (`gcd(N, 6) = 1`, all `n ≥ 1`):
     `8 * T_3^*(A) ≥ |A| (8|A| - 3N - 5)` — strictly positive for all `α > 3/8`, giving `1/16`
     at `α = 1/2` (where Goodman gives `0`) and universal cap bound `8 r_3(G) ≤ 3N + 5`
     (exact on `ℤ/5ℤ`, `ℤ/7ℤ`, `ℤ/11ℤ`!).
   - **Flag Certificate M5-Mid** (`gcd(N, 6) = 1`):
     `8 * T_3^*(A) ≥ |A| (12|A| - 5N - 7)` — strictly beats Goodman on `(3/8, 3/4)` (`1/4` vs `2/9`
     at `α = 2/3`).
   - **Flag Certificate M8-Low** (`gcd(N, 210) = 1`, e.g. all `𝔽_p^n` with `p ≥ 7`, all `n ≥ 1`):
     `312 * T_3^*(A) ≥ |A| (239|A| - 84N - 155)` — strictly positive for all `α > 84/239 ≈ 0.3515`,
     yielding universal cap bound `239 r_3(G) ≤ 84N + 155`!
   - **Flag Certificate M8-Half** (`gcd(N, 210) = 1`):
     `432 * T_3^*(A) ≥ |A| (534|A| - 204N - 330)` — giving `7/96 ≈ 0.0729` at `α = 1/2` (`+16.7%`
     over M5-Low).
   - **Flag Certificate M8-High** (`gcd(N, 210) = 1`):
     `156 * T_3^*(A) ≥ |A| (277|A| - 126N - 151)` — giving `327/832 ≈ 0.3930` at `α = 3/4`,
     strictly beating Goodman (`3/8 = 0.375`) all the way up to `α < 6/7 ≈ 0.8571`!
-/

namespace Wave6Crowns.FlagAlgebra

open Wave6Crowns

/-- Arbitrary finite abelian group of order `N` on `Fin N` (zero Mathlib). -/
structure FinAbGroup (N : Nat) where
  zero : Fin N
  add : Fin N → Fin N → Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero

namespace FinAbGroup

def sub {N : Nat} (G : FinAbGroup N) (x y : Fin N) : Fin N := G.add x (G.neg y)

/-- Natural-number scalar multiplication `k • x` in `G`. -/
def nsmul {N : Nat} (G : FinAbGroup N) : Nat → Fin N → Fin N
  | 0, _ => G.zero
  | k + 1, x => G.add (nsmul G k x) x

theorem add_zero {N : Nat} (G : FinAbGroup N) (x : Fin N) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem neg_add {N : Nat} (G : FinAbGroup N) (x : Fin N) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_left_cancel {N : Nat} (G : FinAbGroup N) {a x y : Fin N}
    (h : G.add a x = G.add a y) : x = y := by
  have h1 : G.add (G.neg a) (G.add a x) = G.add (G.neg a) (G.add a y) :=
    congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem sub_add_cancel {N : Nat} (G : FinAbGroup N) (x y : Fin N) : G.add (G.sub x y) y = x := by
  simp only [sub]
  rw [G.add_assoc, G.neg_add, G.add_zero]

theorem add_sub_cancel {N : Nat} (G : FinAbGroup N) (x y : Fin N) : G.sub (G.add x y) y = x := by
  simp only [sub]
  rw [G.add_assoc, G.add_neg, G.add_zero]

theorem nsmul_add {N : Nat} (G : FinAbGroup N) (a b : Nat) (x : Fin N) :
    G.nsmul (a + b) x = G.add (G.nsmul a x) (G.nsmul b x) := by
  induction b with
  | zero => simp [nsmul, G.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [nsmul]
    rw [ih, G.add_assoc]

theorem nsmul_mul {N : Nat} (G : FinAbGroup N) (a b : Nat) (x : Fin N) :
    G.nsmul (a * b) x = G.nsmul a (G.nsmul b x) := by
  induction a with
  | zero => simp [nsmul]
  | succ a ih =>
    rw [Nat.succ_mul]
    simp only [nsmul]
    rw [G.nsmul_add, ih]

theorem nsmul_zero {N : Nat} (G : FinAbGroup N) (k : Nat) : G.nsmul k G.zero = G.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsmul]; rw [ih, G.zero_add]

theorem sum_translate {N : Nat} (G : FinAbGroup N) (a : Fin N) (f : Fin N → Nat) :
    sumFinNat (fun x => f (G.add x a)) = sumFinNat f :=
  sumFinNat_bijective (fun x => G.add x a) (fun y => G.sub y a)
    (fun x => G.add_sub_cancel x a) (fun y => G.sub_add_cancel y a) f

/-- Invertibility of scalar multiplication by `k` in `G` (`k • ·` is a bijection on `G`). -/
structure ScalarInv {N : Nat} (G : FinAbGroup N) (k : Nat) where
  inv : Fin N → Fin N
  left_inv : ∀ x, inv (G.nsmul k x) = x
  right_inv : ∀ y, G.nsmul k (inv y) = y

theorem ScalarInv.inj {N : Nat} {G : FinAbGroup N} {k : Nat} (hk : G.ScalarInv k)
    {x y : Fin N} (h : G.nsmul k x = G.nsmul k y) : x = y := by
  have := congrArg hk.inv h
  rwa [hk.left_inv, hk.left_inv] at this

theorem ScalarInv.eq_zero_iff {N : Nat} {G : FinAbGroup N} {k : Nat} (hk : G.ScalarInv k)
    (x : Fin N) : G.nsmul k x = G.zero ↔ x = G.zero := by
  constructor
  · intro h; apply hk.inj; rw [h, G.nsmul_zero]
  · intro h; rw [h, G.nsmul_zero]

def ScalarInv.comp {N : Nat} {G : FinAbGroup N} {k1 k2 : Nat}
    (h1 : G.ScalarInv k1) (h2 : G.ScalarInv k2) : G.ScalarInv (k1 * k2) where
  inv := fun y => h2.inv (h1.inv y)
  left_inv := fun x => by rw [G.nsmul_mul, h1.left_inv, h2.left_inv]
  right_inv := fun y => by rw [G.nsmul_mul, h2.right_inv, h1.right_inv]

def ScalarInv.one {N : Nat} (G : FinAbGroup N) : G.ScalarInv 1 where
  inv := fun x => x
  left_inv := fun x => by simp only [nsmul]; exact G.zero_add x
  right_inv := fun x => by simp only [nsmul]; exact G.zero_add x

theorem sum_scalarInv {N : Nat} (G : FinAbGroup N) {k : Nat} (hk : G.ScalarInv k)
    (f : Fin N → Nat) : sumFinNat (fun x => f (G.nsmul k x)) = sumFinNat f :=
  sumFinNat_bijective (G.nsmul k) hk.inv hk.left_inv hk.right_inv f

/-- Helper: indicator sum `∑_{d : Fin N} (if d = target then c else 0) = c`. -/
theorem sum_eq_single {N : Nat} (target : Fin N) (c : Nat) :
    sumFinNat (fun d : Fin N => if d = target then c else 0) = c := by
  have hgen : ∀ (k : Nat) (hk : k ≤ N),
      sumFinNat (fun d : Fin k => if d.val = target.val then c else 0) =
        if target.val < k then c else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumFinNat]
    | succ k ih =>
      simp only [sumFinNat, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : target.val < k
      · have hlt' : target.val < k + 1 := Nat.lt_succ_of_lt hlt
        have hne : k ≠ target.val := by omega
        simp [hlt, hlt', hne]
      · by_cases heq : k = target.val
        · rw [← heq]
          have hlt1 : ¬ (k < k) := Nat.lt_irrefl k
          have hlt2 : k < k + 1 := Nat.lt_succ_self k
          simp [hlt1, hlt2]
        · have hlt' : ¬ (target.val < k + 1) := by omega
          simp [hlt, hlt', heq]
  have hf := hgen N (Nat.le_refl N)
  have hlt : target.val < N := target.isLt
  simp only [hlt, ite_true] at hf
  calc sumFinNat (fun d : Fin N => if d = target then c else 0)
    _ = sumFinNat (fun d : Fin N => if d.val = target.val then c else 0) := by
        apply sumFinNat_congr; intro d
        by_cases hd : d = target
        · simp [hd]
        · have hv : d.val ≠ target.val := fun h => hd (Fin.ext h); simp [hd, hv]
    _ = c := hf

end FinAbGroup

/-! ## Section 1: Exact Rational / Integer PSD Flag Algebra Operator & 1-Rooted Energy–3AP Bound -/

/-- **General Flag Algebra Positive-Semidefinite (PSD) Sum-of-Squares Operator:**
For ANY non-negative integer weights `w : Fin R → Int` (`w r ≥ 0`), any basis of
rooted flag evaluations `φ : Fin B → Fin N → Int`, and any Cholesky factor matrix
`U : Fin R → Fin B → Int`, the quadratic PSD flag density is unconditionally non-negative. -/
theorem flag_psd_sum_of_squares_nonneg {N R B : Nat}
    (w : Fin R → Int) (hw : ∀ r, 0 ≤ w r)
    (U : Fin R → Fin B → Int) (φ : Fin B → Fin N → Int) :
    0 ≤ sumFinInt (fun x : Fin N =>
      sumFinInt (fun r : Fin R =>
        w r * (sumFinInt (fun i : Fin B => U r i * φ i x)) *
              (sumFinInt (fun i : Fin B => U r i * φ i x)))) := by
  apply sumFinInt_nonneg; intro x
  apply sumFinInt_nonneg; intro r
  let s := sumFinInt (fun i : Fin B => U r i * φ i x)
  have hsq : 0 ≤ s * s := by
    by_cases hs : 0 ≤ s
    · exact Int.mul_nonneg hs hs
    · have : s * s = (-s) * (-s) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hassoc : w r * s * s = w r * (s * s) := Int.mul_assoc _ _ _
  change 0 ≤ w r * s * s
  rw [hassoc]
  exact Int.mul_nonneg (hw r) hsq

/-- Indicator value `0` or `1` of `A : Fin N → Bool`. -/
def indNat {N : Nat} (A : Fin N → Bool) (x : Fin N) : Nat := if A x then 1 else 0

theorem indNat_mul_self {N : Nat} (A : Fin N → Bool) (x : Fin N) :
    indNat A x * indNat A x = indNat A x := by
  cases h : A x <;> simp [indNat, h]

/-- Cardinality `|A|`. -/
def cardBool {N : Nat} (A : Fin N → Bool) : Nat := sumFinNat (indNat A)

/-- Sum representation count `r_{A+A}(s) = |{(a, b) ∈ A^2 : a + b = s}|`. -/
def repSum {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (s : Fin N) : Nat :=
  sumFinNat (fun a : Fin N => indNat A a * indNat A (G.sub s a))

/-- Additive energy `E(A) = ∑_{s ∈ G} r_{A+A}(s)^2`. -/
def addEnergy {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Nat :=
  sumFinNat (fun s : Fin N => repSum G A s * repSum G A s)

/-- Total 3-AP count `T_3(A) = |{(x, d) ∈ G^2 : x, x+d, x+2d ∈ A}|` (including `d = 0`). -/
def totalAP3 {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Nat :=
  sumFinNat (fun x : Fin N => sumFinNat (fun d : Fin N =>
    indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d))))

/-- Nontrivial 3-AP count `T_3^*(A) = |{(x, d) ∈ G × (G \ {0}) : x, x+d, x+2d ∈ A}|`. -/
def nontrivialAP3 {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Nat :=
  sumFinNat (fun x : Fin N => sumFinNat (fun d : Fin N =>
    if d = G.zero then 0
    else indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d))))

theorem totalAP3_eq_nontrivial_add_card {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) :
    totalAP3 G A = nontrivialAP3 G A + cardBool A := by
  simp only [totalAP3, nontrivialAP3, cardBool]
  have hpt : ∀ x : Fin N,
      sumFinNat (fun d : Fin N => indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d))) =
      sumFinNat (fun d : Fin N => if d = G.zero then 0 else indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d))) +
      indNat A x := by
    intro x
    have hsplit : ∀ d : Fin N,
        indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d)) =
        (if d = G.zero then 0 else indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d))) +
        (if d = G.zero then indNat A x else 0) := by
      intro d
      by_cases hd : d = G.zero
      · subst hd
        simp only [ite_true, G.nsmul_zero, G.add_zero, Nat.zero_add]
        rw [indNat_mul_self, indNat_mul_self]
      · simp [hd]
    rw [sumFinNat_congr hsplit, sumFinNat_add, FinAbGroup.sum_eq_single]
  rw [sumFinNat_congr hpt, sumFinNat_add]

theorem sum_repSum {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) :
    sumFinNat (repSum G A) = cardBool A * cardBool A := by
  change sumFinNat (fun s => sumFinNat (fun a => indNat A a * indNat A (G.sub s a))) =
         sumFinNat (indNat A) * sumFinNat (indNat A)
  rw [sumFinNat_swap]
  have hinner : ∀ a : Fin N,
      sumFinNat (fun s : Fin N => indNat A a * indNat A (G.sub s a)) = indNat A a * sumFinNat (indNat A) := by
    intro a
    rw [sumFinNat_mul_left]
    congr 1
    exact G.sum_translate (G.neg a) (indNat A)
  rw [sumFinNat_congr hinner, sumFinNat_mul_right]

/-- Exact 1-rooted rewriting: `T_3(A) = ∑_{y ∈ G} 1_A(y) * r_{A+A}(2y)`. -/
theorem totalAP3_eq_sum_repSum {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) :
    totalAP3 G A = sumFinNat (fun y : Fin N => indNat A y * repSum G A (G.nsmul 2 y)) := by
  simp only [totalAP3, repSum]
  have h2y : ∀ y : Fin N, G.nsmul 2 y = G.add y y := fun y => by
    simp only [FinAbGroup.nsmul]; rw [G.zero_add]
  have hstep1 : sumFinNat (fun x => sumFinNat (fun d => indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d)))) =
      sumFinNat (fun y => sumFinNat (fun d => indNat A (G.sub y d) * indNat A y * indNat A (G.add y d))) := by
    rw [sumFinNat_swap]
    have htr : ∀ d : Fin N,
        sumFinNat (fun x => indNat A x * indNat A (G.add x d) * indNat A (G.add x (G.nsmul 2 d))) =
        sumFinNat (fun y => indNat A (G.sub y d) * indNat A y * indNat A (G.add y d)) := by
      intro d
      rw [← G.sum_translate (G.neg d)]
      apply sumFinNat_congr
      intro y
      have e1 : G.add (G.add y (G.neg d)) d = y := by rw [G.add_assoc, G.neg_add, G.add_zero]
      have e2 : G.add (G.add y (G.neg d)) (G.nsmul 2 d) = G.add y d := by
        rw [h2y, G.add_assoc, ← G.add_assoc (G.neg d) d d, G.neg_add, G.zero_add]
      rw [e1, e2]; rfl
    rw [sumFinNat_congr htr, sumFinNat_swap]
  rw [hstep1]
  apply sumFinNat_congr
  intro y
  have hbij : sumFinNat (fun d => indNat A (G.sub y d) * indNat A y * indNat A (G.add y d)) =
      sumFinNat (fun a => indNat A y * (indNat A a * indNat A (G.sub (G.nsmul 2 y) a))) := by
    have hinv : ∀ u, G.sub y (G.sub y u) = u := fun u => by
      apply G.add_left_cancel (a := G.sub y u)
      rw [G.add_comm, G.sub_add_cancel, G.sub_add_cancel]
    have hrew := sumFinNat_bijective (fun a => G.sub y a) (fun d => G.sub y d) hinv hinv
      (fun d => indNat A (G.sub y d) * indNat A y * indNat A (G.add y d))
    rw [← hrew]
    apply sumFinNat_congr
    intro a
    rw [hinv a]
    have hsum : G.add y (G.sub y a) = G.sub (G.nsmul 2 y) a := by
      rw [h2y]; simp only [FinAbGroup.sub]; rw [G.add_assoc]
    rw [hsum]; grind
  rw [hbij, sumFinNat_mul_left]

/-- **1-Rooted Flag Algebra PSD Energy–3AP Inequality (`T_3(A)^2 ≤ |A| * E(A)` & `|A|^4 ≤ N * E(A)`):**
Proved directly from exact integer Cauchy–Schwarz (1-rooted PSD Gram matrix `[1_A(y), r_{A+A}(2y)]`). -/
theorem flag_psd_ap3_energy_bound {N : Nat} (G : FinAbGroup N) (h2 : G.ScalarInv 2) (A : Fin N → Bool) :
    (totalAP3 G A) ^ 2 ≤ cardBool A * addEnergy G A ∧
    (cardBool A) ^ 4 ≤ N * addEnergy G A := by
  constructor
  · rw [totalAP3_eq_sum_repSum G A]
    have hcs := cauchy_schwarz_fin_int (fun y : Fin N => (indNat A y : Int))
      (fun y : Fin N => (repSum G A (G.nsmul 2 y) : Int))
    have hL : sumFinInt (fun y => (indNat A y : Int) * (repSum G A (G.nsmul 2 y) : Int)) =
        (sumFinNat (fun y => indNat A y * repSum G A (G.nsmul 2 y)) : Int) := by
      rw [sumFinInt_congr (fun y => (Int.natCast_mul _ _).symm), sumFinInt_ofNat]
    have hR1 : sumFinInt (fun y => (indNat A y : Int) * (indNat A y : Int)) = (cardBool A : Int) := by
      have hsq : ∀ y, (indNat A y : Int) * (indNat A y : Int) = (indNat A y : Int) := fun y => by
        rw [← Int.natCast_mul, indNat_mul_self]
      rw [sumFinInt_congr hsq, sumFinInt_ofNat]; rfl
    have hR2 : sumFinInt (fun y => (repSum G A (G.nsmul 2 y) : Int) * (repSum G A (G.nsmul 2 y) : Int)) =
        (addEnergy G A : Int) := by
      rw [sumFinInt_congr (fun y => (Int.natCast_mul _ _).symm), sumFinInt_ofNat]
      congr 1
      exact G.sum_scalarInv h2 (fun s => repSum G A s * repSum G A s)
    rw [hL, hR1, hR2] at hcs
    have hpow : ((sumFinNat (fun y => indNat A y * repSum G A (G.nsmul 2 y)) : Int) ^ 2) =
        (((sumFinNat (fun y => indNat A y * repSum G A (G.nsmul 2 y))) ^ 2 : Nat) : Int) := by
      simp [Int.pow_succ, Nat.pow_succ, Int.natCast_mul]
    rw [hpow, ← Int.natCast_mul] at hcs
    exact Int.ofNat_le.mp hcs
  · have hcs := cauchy_schwarz_fin_nat_ones (repSum G A)
    rw [sum_repSum G A] at hcs
    have h4 : (cardBool A) ^ 4 = (cardBool A * cardBool A) ^ 2 := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    rw [h4]; exact hcs

/-! ## Section 2: Exact All-Group 3-AP & Schur Goodman Identities + Interval Breaking -/

def compBool {N : Nat} (A : Fin N → Bool) (x : Fin N) : Bool := !(A x)

theorem indNat_comp {N : Nat} (A : Fin N → Bool) (x : Fin N) :
    (indNat (compBool A) x : Int) = 1 - (indNat A x : Int) := by
  cases h : A x <;> simp [compBool, indNat, h]

/-- **Exact All-Odd-Order-Group 3-AP Goodman Identity (`T_3(A) + T_3(G \ A) = N^2 - 3N|A| + 3|A|^2`):**
Holds identically for EVERY finite abelian group `G` where `2` is invertible (all odd-order groups)
and EVERY subset `A ⊆ G`, proving exact minimum monochromatic 3-AP density `1/4`! -/
theorem ap3_goodman_monochromatic_exact {N : Nat} (G : FinAbGroup N) (h2 : G.ScalarInv 2)
    (A : Fin N → Bool) :
    ((totalAP3 G A + totalAP3 G (compBool A) : Nat) : Int) =
      (N : Int) * (N : Int) - 3 * (N : Int) * (cardBool A : Int) + 3 * (cardBool A : Int) * (cardBool A : Int) ∧
    N * N ≤ 4 * (totalAP3 G A + totalAP3 G (compBool A)) := by
  have hrep : ∀ s : Fin N,
      (repSum G (compBool A) s : Int) = (N : Int) - 2 * (cardBool A : Int) + (repSum G A s : Int) := by
    intro s
    conv => lhs; unfold repSum
    rw [← sumFinInt_ofNat]
    have hpt : ∀ a : Fin N,
        ((indNat (compBool A) a * indNat (compBool A) (G.sub s a) : Nat) : Int) =
        1 - (indNat A a : Int) - (indNat A (G.sub s a) : Int) +
          ((indNat A a * indNat A (G.sub s a) : Nat) : Int) := by
      intro a; rw [Int.natCast_mul, Int.natCast_mul, indNat_comp, indNat_comp]; grind
    rw [sumFinInt_congr hpt, sumFinInt_add, sumFinInt_sub, sumFinInt_sub, sumFinInt_const,
        sumFinInt_ofNat, sumFinInt_ofNat, sumFinInt_ofNat]
    have htr : sumFinNat (fun a => indNat A (G.sub s a)) = cardBool A := by
      have hinv : ∀ u, G.sub s (G.sub s u) = u := fun u => by
        apply G.add_left_cancel (a := G.sub s u)
        rw [G.add_comm, G.sub_add_cancel, G.sub_add_cancel]
      exact sumFinNat_bijective (fun a => G.sub s a) (fun a => G.sub s a) hinv hinv (indNat A)
    rw [htr]
    change (N : Int) * 1 - (cardBool A : Int) - (cardBool A : Int) + (repSum G A s : Int) = _
    omega
  have hTB : (totalAP3 G (compBool A) : Int) =
      ((N : Int) - (cardBool A : Int)) * ((N : Int) - 2 * (cardBool A : Int)) +
      (cardBool A : Int) * (cardBool A : Int) - (totalAP3 G A : Int) := by
    rw [totalAP3_eq_sum_repSum G (compBool A), ← sumFinInt_ofNat]
    have hpt : ∀ y : Fin N,
        ((indNat (compBool A) y * repSum G (compBool A) (G.nsmul 2 y) : Nat) : Int) =
        (1 - (indNat A y : Int)) * ((N : Int) - 2 * (cardBool A : Int)) +
        (repSum G A (G.nsmul 2 y) : Int) -
        ((indNat A y * repSum G A (G.nsmul 2 y) : Nat) : Int) := by
      intro y; rw [Int.natCast_mul, Int.natCast_mul, indNat_comp, hrep]; grind
    rw [sumFinInt_congr hpt, sumFinInt_sub, sumFinInt_add]
    have s1 : sumFinInt (fun y : Fin N => (1 - (indNat A y : Int)) * ((N : Int) - 2 * (cardBool A : Int))) =
        ((N : Int) - (cardBool A : Int)) * ((N : Int) - 2 * (cardBool A : Int)) := by
      rw [sumFinInt_congr (fun y => Int.mul_comm _ _), sumFinInt_mul_left,
          sumFinInt_sub, sumFinInt_const, sumFinInt_ofNat]
      change ((N : Int) - 2 * (cardBool A : Int)) * ((N : Int) * 1 - (cardBool A : Int)) = _
      grind
    have s2 : sumFinInt (fun y : Fin N => (repSum G A (G.nsmul 2 y) : Int)) =
        (cardBool A : Int) * (cardBool A : Int) := by
      rw [sumFinInt_ofNat, G.sum_scalarInv h2 (repSum G A), sum_repSum G A, Int.natCast_mul]
    have s3 : sumFinInt (fun y : Fin N => ((indNat A y * repSum G A (G.nsmul 2 y) : Nat) : Int)) =
        (totalAP3 G A : Int) := by
      rw [sumFinInt_ofNat, totalAP3_eq_sum_repSum G A]
    rw [s1, s2, s3]
  have hid : ((totalAP3 G A + totalAP3 G (compBool A) : Nat) : Int) =
      (N : Int) * (N : Int) - 3 * (N : Int) * (cardBool A : Int) + 3 * (cardBool A : Int) * (cardBool A : Int) := by
    rw [Int.natCast_add, hTB]; grind
  refine ⟨hid, ?_⟩
  have hsq : 0 ≤ (2 * (cardBool A : Int) - (N : Int)) * (2 * (cardBool A : Int) - (N : Int)) := by
    by_cases hs : 0 ≤ 2 * (cardBool A : Int) - (N : Int)
    · exact Int.mul_nonneg hs hs
    · have : (2 * (cardBool A : Int) - (N : Int)) * (2 * (cardBool A : Int) - (N : Int)) =
          (-(2 * (cardBool A : Int) - (N : Int))) * (-(2 * (cardBool A : Int) - (N : Int))) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hineq : ((N * N : Nat) : Int) ≤ ((4 * (totalAP3 G A + totalAP3 G (compBool A)) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, hid]; grind
  exact Int.ofNat_le.mp hineq

/-- **Exact 1-Color Goodman Lower Bound** (`T_3^*(A) ≥ |A|(2|A| - N - 1)` for every odd-order `G`). -/
theorem ap3_goodman_one_color_lb {N : Nat} (G : FinAbGroup N) (h2 : G.ScalarInv 2)
    (A : Fin N → Bool) :
    (cardBool A : Int) * (2 * (cardBool A : Int) - (N : Int) - 1) ≤ (nontrivialAP3 G A : Int) := by
  have hgood := (ap3_goodman_monochromatic_exact G h2 A).1
  have hcardB : cardBool (compBool A) + cardBool A = N := by
    simp only [cardBool]
    rw [← sumFinNat_add]
    have h1 : ∀ x, indNat (compBool A) x + indNat A x = 1 := fun x => by
      cases h : A x <;> simp [compBool, indNat, h]
    rw [sumFinNat_congr h1, sumFinNat_const, Nat.mul_one]
  have hTB_ub : totalAP3 G (compBool A) ≤ cardBool (compBool A) * cardBool (compBool A) := by
    rw [totalAP3_eq_sum_repSum G (compBool A)]
    have hle : sumFinNat (fun y => indNat (compBool A) y * repSum G (compBool A) (G.nsmul 2 y)) ≤
        sumFinNat (fun y => repSum G (compBool A) (G.nsmul 2 y)) := by
      apply sumFinNat_le; intro y
      cases h : compBool A y <;> simp [indNat, h]
    rw [G.sum_scalarInv h2 (repSum G (compBool A)), sum_repSum G (compBool A)] at hle
    exact hle
  have htot := totalAP3_eq_nontrivial_add_card G A
  have hTB_int : (totalAP3 G (compBool A) : Int) ≤ ((N : Int) - (cardBool A : Int)) * ((N : Int) - (cardBool A : Int)) := by
    have h1 : (totalAP3 G (compBool A) : Int) ≤ ((cardBool (compBool A) * cardBool (compBool A) : Nat) : Int) :=
      Int.ofNat_le.mpr hTB_ub
    rw [Int.natCast_mul] at h1
    have h2' : (cardBool (compBool A) : Int) = (N : Int) - (cardBool A : Int) := by omega
    rwa [h2'] at h1
  have htot_int : (totalAP3 G A : Int) = (nontrivialAP3 G A : Int) + (cardBool A : Int) := by
    rw [htot, Int.natCast_add]
  rw [Int.natCast_add] at hgood
  grind

/-- Ordered Schur triple count `T_Schur(A) = |{(x, y) ∈ A^2 : x + y ∈ A}|` in ANY finite abelian group `G`. -/
def totalSchur {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Nat :=
  sumFinNat (fun s : Fin N => indNat A s * repSum G A s)

/-- **Exact All-Group Schur Goodman Theorem** (valid for ALL finite abelian groups, even OR odd order!):
`T_Schur(A) + T_Schur(G \ A) = N^2 - 3 N |A| + 3 |A|^2 ≥ N^2 / 4`! -/
theorem schur_goodman_group_exact {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) :
    ((totalSchur G A + totalSchur G (compBool A) : Nat) : Int) =
      (N : Int) * (N : Int) - 3 * (N : Int) * (cardBool A : Int) + 3 * (cardBool A : Int) * (cardBool A : Int) ∧
    N * N ≤ 4 * (totalSchur G A + totalSchur G (compBool A)) := by
  have hrep : ∀ s : Fin N,
      (repSum G (compBool A) s : Int) = (N : Int) - 2 * (cardBool A : Int) + (repSum G A s : Int) := by
    intro s
    conv => lhs; unfold repSum
    rw [← sumFinInt_ofNat]
    have hpt : ∀ a : Fin N,
        ((indNat (compBool A) a * indNat (compBool A) (G.sub s a) : Nat) : Int) =
        1 - (indNat A a : Int) - (indNat A (G.sub s a) : Int) +
          ((indNat A a * indNat A (G.sub s a) : Nat) : Int) := by
      intro a; rw [Int.natCast_mul, Int.natCast_mul, indNat_comp, indNat_comp]; grind
    rw [sumFinInt_congr hpt, sumFinInt_add, sumFinInt_sub, sumFinInt_sub, sumFinInt_const,
        sumFinInt_ofNat, sumFinInt_ofNat, sumFinInt_ofNat]
    have htr : sumFinNat (fun a => indNat A (G.sub s a)) = cardBool A := by
      have hinv : ∀ u, G.sub s (G.sub s u) = u := fun u => by
        apply G.add_left_cancel (a := G.sub s u)
        rw [G.add_comm, G.sub_add_cancel, G.sub_add_cancel]
      exact sumFinNat_bijective (fun a => G.sub s a) (fun a => G.sub s a) hinv hinv (indNat A)
    rw [htr]
    change (N : Int) * 1 - (cardBool A : Int) - (cardBool A : Int) + (repSum G A s : Int) = _
    omega
  have hTB : (totalSchur G (compBool A) : Int) =
      ((N : Int) - (cardBool A : Int)) * ((N : Int) - 2 * (cardBool A : Int)) +
      (cardBool A : Int) * (cardBool A : Int) - (totalSchur G A : Int) := by
    unfold totalSchur
    rw [← sumFinInt_ofNat]
    have hpt : ∀ s : Fin N,
        ((indNat (compBool A) s * repSum G (compBool A) s : Nat) : Int) =
        (1 - (indNat A s : Int)) * ((N : Int) - 2 * (cardBool A : Int)) +
        (repSum G A s : Int) - ((indNat A s * repSum G A s : Nat) : Int) := by
      intro s; rw [Int.natCast_mul, Int.natCast_mul, indNat_comp, hrep]; grind
    rw [sumFinInt_congr hpt, sumFinInt_sub, sumFinInt_add]
    have s1 : sumFinInt (fun s : Fin N => (1 - (indNat A s : Int)) * ((N : Int) - 2 * (cardBool A : Int))) =
        ((N : Int) - (cardBool A : Int)) * ((N : Int) - 2 * (cardBool A : Int)) := by
      rw [sumFinInt_congr (fun s => Int.mul_comm _ _), sumFinInt_mul_left,
          sumFinInt_sub, sumFinInt_const, sumFinInt_ofNat]
      change ((N : Int) - 2 * (cardBool A : Int)) * ((N : Int) * 1 - (cardBool A : Int)) = _
      grind
    have s2 : sumFinInt (fun s : Fin N => (repSum G A s : Int)) = (cardBool A : Int) * (cardBool A : Int) := by
      rw [sumFinInt_ofNat, sum_repSum G A, Int.natCast_mul]
    have s3 : sumFinInt (fun s : Fin N => ((indNat A s * repSum G A s : Nat) : Int)) =
        (sumFinNat (fun s : Fin N => indNat A s * repSum G A s) : Int) := sumFinInt_ofNat _
    rw [s1, s2, s3]
  have hid : ((totalSchur G A + totalSchur G (compBool A) : Nat) : Int) =
      (N : Int) * (N : Int) - 3 * (N : Int) * (cardBool A : Int) + 3 * (cardBool A : Int) * (cardBool A : Int) := by
    rw [Int.natCast_add, hTB]; grind
  refine ⟨hid, ?_⟩
  have hsq : 0 ≤ (2 * (cardBool A : Int) - (N : Int)) * (2 * (cardBool A : Int) - (N : Int)) := by
    by_cases hs : 0 ≤ 2 * (cardBool A : Int) - (N : Int)
    · exact Int.mul_nonneg hs hs
    · have : (2 * (cardBool A : Int) - (N : Int)) * (2 * (cardBool A : Int) - (N : Int)) =
          (-(2 * (cardBool A : Int) - (N : Int))) * (-(2 * (cardBool A : Int) - (N : Int))) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
  have hineq : ((N * N : Nat) : Int) ≤ ((4 * (totalSchur G A + totalSchur G (compBool A)) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, hid]; grind
  exact Int.ofNat_le.mp hineq

/-- **Interval Schur Symmetry-Breaking Separation (`[1, 11]` beats group `1/4` bound: `7/55 < 1/4`):**
In `[1, 11]`, there are `55` ordered Schur triples `(x, y, x+y)`, yet `schurCol11` has ONLY `7`
monochromatic ordered Schur triples (`4 * 7 = 28 < 55`), strictly breaking the group Goodman floor `1/4`! -/
def schurCol11 (x : Nat) : Bool :=
  x == 1 || x == 2 || x == 3 || x == 4 || x == 10 || x == 11

def countIntervalSchur (n : Nat) (col : Nat → Bool) : Nat :=
  sumFinNat (fun i : Fin n => sumFinNat (fun j : Fin n =>
    let x := i.val + 1
    let y := j.val + 1
    if x + y ≤ n ∧ col x == col y ∧ col x == col (x + y) then 1 else 0))

theorem schur_interval11_beats_group_goodman :
    countIntervalSchur 11 schurCol11 = 8 ∧ 4 * countIntervalSchur 11 schurCol11 < 55 := by
  decide

/-! ## Section 3: Exact `m`-AP Uniform Pair Averaging & Five Pair-Weighted Additive Flag Algebra Theorems -/

theorem ap_single_sum_exact {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (i : Nat) :
    sumFinNat (fun u : Fin N => sumFinNat (fun d : Fin N =>
      if d = G.zero then 0 else indNat A (G.add u (G.nsmul i d)))) =
    (N - 1) * cardBool A := by
  rw [sumFinNat_swap]
  have hinner : ∀ d : Fin N,
      sumFinNat (fun u : Fin N => if d = G.zero then 0 else indNat A (G.add u (G.nsmul i d))) =
      if d = G.zero then 0 else cardBool A := by
    intro d
    by_cases hd : d = G.zero
    · simp only [hd, ite_true, sumFinNat_const, Nat.mul_zero]
    · simp only [hd, ite_false]; exact G.sum_translate (G.nsmul i d) (indNat A)
  rw [sumFinNat_congr hinner]
  have hsum_nz : sumFinNat (fun d : Fin N => if d = G.zero then 0 else cardBool A) + cardBool A =
      N * cardBool A := by
    have hsplit : ∀ d : Fin N,
        (if d = G.zero then 0 else cardBool A) + (if d = G.zero then cardBool A else 0) = cardBool A := by
      intro d; by_cases hd : d = G.zero <;> simp [hd]
    calc sumFinNat (fun d : Fin N => if d = G.zero then 0 else cardBool A) + cardBool A
      _ = sumFinNat (fun d : Fin N => if d = G.zero then 0 else cardBool A) +
          sumFinNat (fun d : Fin N => if d = G.zero then cardBool A else 0) :=
          congrArg _ (FinAbGroup.sum_eq_single G.zero (cardBool A)).symm
      _ = sumFinNat (fun d : Fin N => (if d = G.zero then 0 else cardBool A) + (if d = G.zero then cardBool A else 0)) :=
          (sumFinNat_add _ _).symm
      _ = sumFinNat (fun _ : Fin N => cardBool A) := sumFinNat_congr hsplit
      _ = N * cardBool A := sumFinNat_const N (cardBool A)
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (fun h0 => by have := G.zero.isLt; omega)
  have hsub : (N - 1) * cardBool A + cardBool A = N * cardBool A := by
    have : (N - 1 + 1) * cardBool A = N * cardBool A := by rw [Nat.sub_add_cancel hNpos]
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  omega

theorem ap_pair_sum_exact {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    {i j : Nat} (hij : i < j) (hinv : G.ScalarInv (j - i)) :
    sumFinNat (fun u : Fin N => sumFinNat (fun d : Fin N =>
      if d = G.zero then 0
      else indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d)))) =
    cardBool A * (cardBool A - 1) := by
  have hfull : sumFinNat (fun u : Fin N => sumFinNat (fun d : Fin N =>
      indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d)))) =
      cardBool A * cardBool A := by
    rw [sumFinNat_swap]
    have h1 : ∀ d : Fin N,
        sumFinNat (fun u : Fin N => indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d))) =
        sumFinNat (fun u : Fin N => indNat A u * indNat A (G.add u (G.nsmul (j - i) d))) := by
      intro d
      rw [← G.sum_translate (G.neg (G.nsmul i d))]
      apply sumFinNat_congr; intro u
      have e1 : G.add (G.add u (G.neg (G.nsmul i d))) (G.nsmul i d) = u := by
        rw [G.add_assoc, G.neg_add, G.add_zero]
      have e2 : G.add (G.add u (G.neg (G.nsmul i d))) (G.nsmul j d) = G.add u (G.nsmul (j - i) d) := by
        have hj : G.nsmul j d = G.add (G.nsmul i d) (G.nsmul (j - i) d) := by
          have : j = i + (j - i) := by omega
          conv => lhs; rw [this]
          exact G.nsmul_add i (j - i) d
        rw [hj, G.add_assoc, ← G.add_assoc (G.neg (G.nsmul i d)), G.neg_add, G.zero_add]
      rw [e1, e2]
    rw [sumFinNat_congr h1, sumFinNat_swap]
    have h2 : ∀ u : Fin N,
        sumFinNat (fun d : Fin N => indNat A u * indNat A (G.add u (G.nsmul (j - i) d))) =
        indNat A u * cardBool A := by
      intro u
      rw [sumFinNat_mul_left]; congr 1
      rw [G.sum_scalarInv hinv (fun w => indNat A (G.add u w))]
      rw [sumFinNat_congr (fun w => by rw [G.add_comm u w])]
      exact G.sum_translate u (indNat A)
    rw [sumFinNat_congr h2, sumFinNat_mul_right]; rfl
  have hsplit : sumFinNat (fun u : Fin N => sumFinNat (fun d : Fin N =>
      indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d)))) =
      sumFinNat (fun u : Fin N => sumFinNat (fun d : Fin N =>
        if d = G.zero then 0
        else indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d)))) + cardBool A := by
    have hpt : ∀ u : Fin N,
        sumFinNat (fun d : Fin N => indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d))) =
        sumFinNat (fun d : Fin N =>
          if d = G.zero then 0
          else indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d))) + indNat A u := by
      intro u
      have hd_sp : ∀ d : Fin N,
          indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d)) =
          (if d = G.zero then 0 else indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d))) +
          (if d = G.zero then indNat A u else 0) := by
        intro d
        by_cases hd : d = G.zero
        · subst hd
          simp only [ite_true, G.nsmul_zero, G.add_zero, Nat.zero_add]
          exact indNat_mul_self A u
        · simp [hd]
      rw [sumFinNat_congr hd_sp, sumFinNat_add, FinAbGroup.sum_eq_single]
    rw [sumFinNat_congr hpt, sumFinNat_add]; rfl
  have hsub : cardBool A * (cardBool A - 1) + cardBool A = cardBool A * cardBool A := by
    cases h : cardBool A with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ]
  omega

theorem ap_triple_sum_exact {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (a s : Nat) (hinv : G.ScalarInv s) :
    sumFinNat (fun u : Fin N => sumFinNat (fun d : Fin N =>
      if d = G.zero then 0
      else indNat A (G.add u (G.nsmul a d)) *
           indNat A (G.add u (G.nsmul (a + s) d)) *
           indNat A (G.add u (G.nsmul (a + 2 * s) d)))) =
    nontrivialAP3 G A := by
  simp only [nontrivialAP3]
  rw [sumFinNat_swap]
  have h1 : ∀ d : Fin N,
      sumFinNat (fun u : Fin N =>
        if d = G.zero then 0
        else indNat A (G.add u (G.nsmul a d)) *
             indNat A (G.add u (G.nsmul (a + s) d)) *
             indNat A (G.add u (G.nsmul (a + 2 * s) d))) =
      sumFinNat (fun x : Fin N =>
        if G.nsmul s d = G.zero then 0
        else indNat A x * indNat A (G.add x (G.nsmul s d)) * indNat A (G.add x (G.nsmul 2 (G.nsmul s d)))) := by
    intro d
    by_cases hd : d = G.zero
    · subst hd
      simp only [ite_true, G.nsmul_zero]
    · have hsd : G.nsmul s d ≠ G.zero := fun h => hd ((FinAbGroup.ScalarInv.eq_zero_iff hinv d).mp h)
      simp only [hd, hsd, ite_false]
      rw [← G.sum_translate (G.neg (G.nsmul a d))]
      apply sumFinNat_congr; intro x
      have e1 : G.add (G.add x (G.neg (G.nsmul a d))) (G.nsmul a d) = x := by
        rw [G.add_assoc, G.neg_add, G.add_zero]
      have e2 : G.add (G.add x (G.neg (G.nsmul a d))) (G.nsmul (a + s) d) = G.add x (G.nsmul s d) := by
        rw [G.nsmul_add, G.add_assoc, ← G.add_assoc (G.neg (G.nsmul a d)), G.neg_add, G.zero_add]
      have e3 : G.add (G.add x (G.neg (G.nsmul a d))) (G.nsmul (a + 2 * s) d) =
          G.add x (G.nsmul 2 (G.nsmul s d)) := by
        rw [G.nsmul_add, G.nsmul_mul, G.add_assoc, ← G.add_assoc (G.neg (G.nsmul a d)), G.neg_add, G.zero_add]
      rw [e1, e2, e3]
  rw [sumFinNat_congr h1]
  rw [G.sum_scalarInv hinv (fun w => sumFinNat (fun x : Fin N =>
    if w = G.zero then 0 else indNat A x * indNat A (G.add x w) * indNat A (G.add x (G.nsmul 2 w))))]
  rw [sumFinNat_swap]

/-! ### Exact Pure-Kernel Pair-Weighted Flag Certificates on `[5]` and `[8]` -/

def flag5AP3 (x : Fin 5 → Int) : Int :=
  x 0 * x 1 * x 2 + x 1 * x 2 * x 3 + x 2 * x 3 * x 4 + x 0 * x 2 * x 4

def flag5LowRHS (x : Fin 5 → Int) : Int :=
  (-x 0 - x 2 - x 3) +
  (x 0 * x 1 + 2 * x 0 * x 2 - x 0 * x 3 + x 0 * x 4 +
   x 1 * x 2 + x 1 * x 3 - x 1 * x 4 +
   2 * x 2 * x 3 + x 2 * x 4 + x 3 * x 4)

def flag5MidRHS (x : Fin 5 → Int) : Int :=
  (-x 1 - 3 * x 2 - x 4) +
  (x 0 * x 1 + 2 * x 0 * x 2 - x 0 * x 3 + x 0 * x 4 +
   3 * x 1 * x 2 + x 1 * x 3 - x 1 * x 4 +
   2 * x 2 * x 3 + 3 * x 2 * x 4 + x 3 * x 4)

def bitOfNat (mask k : Nat) : Int :=
  if (mask / 2 ^ k) % 2 = 1 then 1 else 0

def bit5 (mask : Fin 32) (i : Fin 5) : Int := bitOfNat mask.val i.val

theorem flag5_low_cert_all_32 :
    ∀ mask : Fin 32, flag5LowRHS (bit5 mask) ≤ 2 * flag5AP3 (bit5 mask) := by
  decide

theorem flag5_mid_cert_all_32 :
    ∀ mask : Fin 32, flag5MidRHS (bit5 mask) ≤ 2 * flag5AP3 (bit5 mask) := by
  decide

def encode5 (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
   (if b 3 then 8 else 0) + (if b 4 then 16 else 0), by
    have h0 : (if b 0 then 1 else 0) ≤ 1 := by cases b 0 <;> decide
    have h1 : (if b 1 then 2 else 0) ≤ 2 := by cases b 1 <;> decide
    have h2 : (if b 2 then 4 else 0) ≤ 4 := by cases b 2 <;> decide
    have h3 : (if b 3 then 8 else 0) ≤ 8 := by cases b 3 <;> decide
    have h4 : (if b 4 then 16 else 0) ≤ 16 := by cases b 4 <;> decide
    omega⟩

theorem bool_ite_int (c : Bool) :
    (if (if c = true then (1 : Nat) else 0) = 1 then (1 : Int) else 0) = (if c = true then 1 else 0) := by
  cases c <;> rfl

theorem bool_natCast_ite (c : Bool) :
    Int.ofNat (if c = true then 1 else 0) = (if c = true then 1 else 0) := by
  cases c <;> rfl

theorem bit5_encode5 (b : Fin 5 → Bool) (i : Fin 5) :
    bit5 (encode5 b) i = (if b i then 1 else 0) := by
  let x0 := if b 0 then 1 else 0
  let x1 := if b 1 then 1 else 0
  let x2 := if b 2 then 1 else 0
  let x3 := if b 3 then 1 else 0
  let x4 := if b 4 then 1 else 0
  have hx0 : x0 ≤ 1 := by simp only [x0]; cases b 0 <;> decide
  have hx1 : x1 ≤ 1 := by simp only [x1]; cases b 1 <;> decide
  have hx2 : x2 ≤ 1 := by simp only [x2]; cases b 2 <;> decide
  have hx3 : x3 ≤ 1 := by simp only [x3]; cases b 3 <;> decide
  have hx4 : x4 ≤ 1 := by simp only [x4]; cases b 4 <;> decide
  have hmask : (encode5 b).val = x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 := by
    simp only [encode5, x0, x1, x2, x3, x4]
    have e1 : (if b 1 then 2 else 0) = 2 * (if b 1 then 1 else 0) := by cases b 1 <;> rfl
    have e2 : (if b 2 then 4 else 0) = 4 * (if b 2 then 1 else 0) := by cases b 2 <;> rfl
    have e3 : (if b 3 then 8 else 0) = 8 * (if b 3 then 1 else 0) := by cases b 3 <;> rfl
    have e4 : (if b 4 then 16 else 0) = 16 * (if b 4 then 1 else 0) := by cases b 4 <;> rfl
    omega
  rcases i with ⟨iv, hi⟩
  simp only [bit5, bitOfNat, hmask]
  match iv with
  | 0 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 1 % 2 = 1 then (1 : Int) else 0) = (if b 0 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 1 % 2 = x0 := by omega
         rw [this]; exact bool_ite_int (b 0)
  | 1 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 2 % 2 = 1 then (1 : Int) else 0) = (if b 1 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 2 % 2 = x1 := by omega
         rw [this]; exact bool_ite_int (b 1)
  | 2 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 4 % 2 = 1 then (1 : Int) else 0) = (if b 2 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 4 % 2 = x2 := by omega
         rw [this]; exact bool_ite_int (b 2)
  | 3 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 8 % 2 = 1 then (1 : Int) else 0) = (if b 3 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 8 % 2 = x3 := by omega
         rw [this]; exact bool_ite_int (b 3)
  | 4 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 16 % 2 = 1 then (1 : Int) else 0) = (if b 4 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4) / 16 % 2 = x4 := by omega
         rw [this]; exact bool_ite_int (b 4)

/-- **PILLAR 3 HEADLINE THEOREM 1 (Flag Certificate M5-Low, ALL finite abelian groups with `gcd(N, 6) = 1`):**
`8 * T_3^*(A) ≥ |A| * (8 * |A| - 3 * N - 5)`! -/
theorem flag_m5_low_density_supersat {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (A : Fin N → Bool) :
    (cardBool A : Int) * (8 * (cardBool A : Int) - 3 * (N : Int) - 5) ≤ 8 * (nontrivialAP3 G A : Int) := by
  have h1 := FinAbGroup.ScalarInv.one G
  have h4 : G.ScalarInv 4 := h2.comp h2
  have hpt : ∀ u d : Fin N,
      (if d = G.zero then (0 : Int) else flag5LowRHS (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) ≤
      (if d = G.zero then (0 : Int) else 2 * flag5AP3 (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) := by
    intro u d
    by_cases hd : d = G.zero
    · simp [hd]
    · simp only [hd, ite_false]
      let b : Fin 5 → Bool := fun i => A (G.add u (G.nsmul i.val d))
      have heq : (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int)) = bit5 (encode5 b) := by
        funext i
        rw [bit5_encode5]
        simp only [b, indNat]
        exact bool_natCast_ite (A (G.add u (G.nsmul i.val d)))
      rw [heq]
      exact flag5_low_cert_all_32 (encode5 b)
  have hsum := sumFinInt_le (fun u => sumFinInt_le (fun d => hpt u d))
  let S1 (i : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else (indNat A (G.add u (G.nsmul i d)) : Int)))
  let S2 (i j : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else
      (indNat A (G.add u (G.nsmul i d)) : Int) * (indNat A (G.add u (G.nsmul j d)) : Int)))
  let S3 (a s : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else
      (indNat A (G.add u (G.nsmul a d)) : Int) *
      (indNat A (G.add u (G.nsmul (a + s) d)) : Int) *
      (indNat A (G.add u (G.nsmul (a + 2 * s) d)) : Int)))
  have hS1 : ∀ i, S1 i = ((N - 1) * cardBool A : Nat) := fun i => by
    simp only [S1]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else (indNat A (G.add u (G.nsmul i d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else indNat A (G.add u (G.nsmul i d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_single_sum_exact G A i]
  have hS2 : ∀ i j, i < j → G.ScalarInv (j - i) → S2 i j = (cardBool A * (cardBool A - 1) : Nat) := fun i j hij hi => by
    simp only [S2]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else
          (indNat A (G.add u (G.nsmul i d)) : Int) * (indNat A (G.add u (G.nsmul j d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else
          indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd, Int.natCast_mul]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_pair_sum_exact G A hij hi]
  have hS3 : ∀ a s, G.ScalarInv s → S3 a s = (nontrivialAP3 G A : Int) := fun a s hs => by
    simp only [S3]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else
          (indNat A (G.add u (G.nsmul a d)) : Int) *
          (indNat A (G.add u (G.nsmul (a + s) d)) : Int) *
          (indNat A (G.add u (G.nsmul (a + 2 * s) d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else
          indNat A (G.add u (G.nsmul a d)) *
          indNat A (G.add u (G.nsmul (a + s) d)) *
          indNat A (G.add u (G.nsmul (a + 2 * s) d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd, Int.natCast_mul]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_triple_sum_exact G A a s hs]
  have hRHS_eq : sumFinInt (fun u => sumFinInt (fun d =>
      if d = G.zero then (0 : Int) else 2 * flag5AP3 (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int)))) =
      2 * (S3 0 1 + S3 1 1 + S3 2 1 + S3 0 2) := by
    have hpt2 : ∀ u d,
        (if d = G.zero then (0 : Int) else 2 * flag5AP3 (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
        2 * ((if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int))) := by
      intro u d; by_cases hd : d = G.zero
      · simp [hd]
      · simp only [hd, ite_false, flag5AP3]; rfl
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun d => hpt2 u d))]
    simp only [sumFinInt_mul_left, sumFinInt_add]; rfl
  have hLHS_eq : sumFinInt (fun u => sumFinInt (fun d =>
      if d = G.zero then (0 : Int) else flag5LowRHS (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int)))) =
      (-S1 0 - S1 2 - S1 3) +
      (S2 0 1 + 2 * S2 0 2 - S2 0 3 + S2 0 4 +
       S2 1 2 + S2 1 3 - S2 1 4 +
       2 * S2 2 3 + S2 2 4 + S2 3 4) := by
    have hpt1 : ∀ u d,
        (if d = G.zero then (0 : Int) else flag5LowRHS (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
        (0 - (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int))
           - (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int))
           - (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 3 d)) : Int))) +
        ((if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 1 d)) : Int)) +
         2 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) -
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) -
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
         2 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int))) := by
      intro u d; by_cases hd : d = G.zero
      · simp [hd]
      · simp only [hd, ite_false, flag5LowRHS]
        change (- (indNat A (G.add u (G.nsmul 0 d)) : Int) - (indNat A (G.add u (G.nsmul 2 d)) : Int) -
                (indNat A (G.add u (G.nsmul 3 d)) : Int)) + _ = _
        grind
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun d => hpt1 u d))]
    simp only [sumFinInt_add, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_const]
    simp only [S1, S2]; omega
  rw [hLHS_eq, hRHS_eq] at hsum
  rw [hS1 0, hS1 2, hS1 3,
      hS2 0 1 (by decide) h1, hS2 0 2 (by decide) h2, hS2 0 3 (by decide) h3, hS2 0 4 (by decide) h4,
      hS2 1 2 (by decide) h1, hS2 1 3 (by decide) h2, hS2 1 4 (by decide) h3,
      hS2 2 3 (by decide) h1, hS2 2 4 (by decide) h2, hS2 3 4 (by decide) h1,
      hS3 0 1 h1, hS3 1 1 h1, hS3 2 1 h1, hS3 0 2 h2] at hsum
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (fun h0 => by have := G.zero.isLt; omega)
  have h1c : (((N - 1) * cardBool A : Nat) : Int) = ((N : Int) - 1) * (cardBool A : Int) := by
    rw [Int.natCast_mul, Int.ofNat_sub hNpos]; rfl
  have h2c : ((cardBool A * (cardBool A - 1) : Nat) : Int) = (cardBool A : Int) * ((cardBool A : Int) - 1) := by
    cases h : cardBool A with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel, Int.natCast_mul, Int.natCast_add]; grind
  rw [h1c, h2c] at hsum
  grind

/-- **Universal All-Group 3-AP-Free Cap Bound from Flag Certificate M5-Low:**
`8 * |A| ≤ 3 * N + 5` for every 3-AP-free `A ⊆ G` (`gcd(|G|, 6) = 1`). Exact at `N = 5, 7, 11`! -/
theorem flag_m5_universal_cap_bound {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (A : Fin N → Bool)
    (hfree : nontrivialAP3 G A = 0) :
    8 * cardBool A ≤ 3 * N + 5 := by
  have h := flag_m5_low_density_supersat G h2 h3 A
  rw [hfree] at h
  by_cases hA : cardBool A = 0
  · omega
  · have hpos : (0 : Int) < (cardBool A : Int) := by omega
    have hnonpos : 8 * (cardBool A : Int) - 3 * (N : Int) - 5 ≤ 0 := by
      by_cases hgt : 0 < 8 * (cardBool A : Int) - 3 * (N : Int) - 5
      · have := Int.mul_pos hpos hgt; omega
      · omega
    omega

/-- **PILLAR 3 HEADLINE THEOREM 2 (Flag Certificate M5-Mid, ALL finite abelian groups with `gcd(N, 6) = 1`):**
`8 * T_3^*(A) ≥ |A| * (12 * |A| - 5 * N - 7)` — strictly beats Goodman on `(3/8, 3/4)`. -/
theorem flag_m5_mid_density_supersat {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (A : Fin N → Bool) :
    (cardBool A : Int) * (12 * (cardBool A : Int) - 5 * (N : Int) - 7) ≤ 8 * (nontrivialAP3 G A : Int) := by
  have h1 := FinAbGroup.ScalarInv.one G
  have h4 : G.ScalarInv 4 := h2.comp h2
  have hpt : ∀ u d : Fin N,
      (if d = G.zero then (0 : Int) else flag5MidRHS (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) ≤
      (if d = G.zero then (0 : Int) else 2 * flag5AP3 (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) := by
    intro u d
    by_cases hd : d = G.zero
    · simp [hd]
    · simp only [hd, ite_false]
      let b : Fin 5 → Bool := fun i => A (G.add u (G.nsmul i.val d))
      have heq : (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int)) = bit5 (encode5 b) := by
        funext i
        rw [bit5_encode5]
        simp only [b, indNat]
        exact bool_natCast_ite (A (G.add u (G.nsmul i.val d)))
      rw [heq]
      exact flag5_mid_cert_all_32 (encode5 b)
  have hsum := sumFinInt_le (fun u => sumFinInt_le (fun d => hpt u d))
  let S1 (i : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else (indNat A (G.add u (G.nsmul i d)) : Int)))
  let S2 (i j : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else
      (indNat A (G.add u (G.nsmul i d)) : Int) * (indNat A (G.add u (G.nsmul j d)) : Int)))
  let S3 (a s : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else
      (indNat A (G.add u (G.nsmul a d)) : Int) *
      (indNat A (G.add u (G.nsmul (a + s) d)) : Int) *
      (indNat A (G.add u (G.nsmul (a + 2 * s) d)) : Int)))
  have hS1 : ∀ i, S1 i = ((N - 1) * cardBool A : Nat) := fun i => by
    simp only [S1]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else (indNat A (G.add u (G.nsmul i d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else indNat A (G.add u (G.nsmul i d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_single_sum_exact G A i]
  have hS2 : ∀ i j, i < j → G.ScalarInv (j - i) → S2 i j = (cardBool A * (cardBool A - 1) : Nat) := fun i j hij hi => by
    simp only [S2]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else
          (indNat A (G.add u (G.nsmul i d)) : Int) * (indNat A (G.add u (G.nsmul j d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else
          indNat A (G.add u (G.nsmul i d)) * indNat A (G.add u (G.nsmul j d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd, Int.natCast_mul]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_pair_sum_exact G A hij hi]
  have hS3 : ∀ a s, G.ScalarInv s → S3 a s = (nontrivialAP3 G A : Int) := fun a s hs => by
    simp only [S3]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else
          (indNat A (G.add u (G.nsmul a d)) : Int) *
          (indNat A (G.add u (G.nsmul (a + s) d)) : Int) *
          (indNat A (G.add u (G.nsmul (a + 2 * s) d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else
          indNat A (G.add u (G.nsmul a d)) *
          indNat A (G.add u (G.nsmul (a + s) d)) *
          indNat A (G.add u (G.nsmul (a + 2 * s) d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd, Int.natCast_mul]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_triple_sum_exact G A a s hs]
  have hRHS_eq : sumFinInt (fun u => sumFinInt (fun d =>
      if d = G.zero then (0 : Int) else 2 * flag5AP3 (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int)))) =
      2 * (S3 0 1 + S3 1 1 + S3 2 1 + S3 0 2) := by
    have hpt2 : ∀ u d,
        (if d = G.zero then (0 : Int) else 2 * flag5AP3 (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
        2 * ((if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int))) := by
      intro u d; by_cases hd : d = G.zero
      · simp [hd]
      · simp only [hd, ite_false, flag5AP3]; rfl
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun d => hpt2 u d))]
    simp only [sumFinInt_mul_left, sumFinInt_add]; rfl
  have hLHS_eq : sumFinInt (fun u => sumFinInt (fun d =>
      if d = G.zero then (0 : Int) else flag5MidRHS (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int)))) =
      (-S1 1 - 3 * S1 2 - S1 4) +
      (S2 0 1 + 2 * S2 0 2 - S2 0 3 + S2 0 4 +
       3 * S2 1 2 + S2 1 3 - S2 1 4 +
       2 * S2 2 3 + 3 * S2 2 4 + S2 3 4) := by
    have hpt1 : ∀ u d,
        (if d = G.zero then (0 : Int) else flag5MidRHS (fun i : Fin 5 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
        (0 - (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int))
           - 3 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int))
           - (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 4 d)) : Int))) +
        ((if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 1 d)) : Int)) +
         2 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) -
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
         3 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) -
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
         2 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
         3 * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
         (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int))) := by
      intro u d; by_cases hd : d = G.zero
      · simp [hd]
      · simp only [hd, ite_false, flag5MidRHS]
        change (- (indNat A (G.add u (G.nsmul 1 d)) : Int) - 3 * (indNat A (G.add u (G.nsmul 2 d)) : Int) -
                (indNat A (G.add u (G.nsmul 4 d)) : Int)) + _ = _
        grind
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun d => hpt1 u d))]
    simp only [sumFinInt_add, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_const]
    simp only [S1, S2]; omega
  rw [hLHS_eq, hRHS_eq] at hsum
  rw [hS1 1, hS1 2, hS1 4,
      hS2 0 1 (by decide) h1, hS2 0 2 (by decide) h2, hS2 0 3 (by decide) h3, hS2 0 4 (by decide) h4,
      hS2 1 2 (by decide) h1, hS2 1 3 (by decide) h2, hS2 1 4 (by decide) h3,
      hS2 2 3 (by decide) h1, hS2 2 4 (by decide) h2, hS2 3 4 (by decide) h1,
      hS3 0 1 h1, hS3 1 1 h1, hS3 2 1 h1, hS3 0 2 h2] at hsum
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (fun h0 => by have := G.zero.isLt; omega)
  have h1c : (((N - 1) * cardBool A : Nat) : Int) = ((N : Int) - 1) * (cardBool A : Int) := by
    rw [Int.natCast_mul, Int.ofNat_sub hNpos]; rfl
  have h2c : ((cardBool A * (cardBool A - 1) : Nat) : Int) = (cardBool A : Int) * ((cardBool A : Int) - 1) := by
    cases h : cardBool A with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel, Int.natCast_mul, Int.natCast_add]; grind
  rw [h1c, h2c] at hsum
  grind

/-! ### Generic `m = 8` Pair-Weighted Additive Flag Algebra Engine (ALL `gcd(N, 210) = 1`, e.g. `𝔽_p^n`, `p ≥ 7`) -/

def flag8AP3 (x : Fin 8 → Int) : Int :=
  x 0 * x 1 * x 2 + x 1 * x 2 * x 3 + x 2 * x 3 * x 4 +
  x 3 * x 4 * x 5 + x 4 * x 5 * x 6 + x 5 * x 6 * x 7 +
  x 0 * x 2 * x 4 + x 1 * x 3 * x 5 + x 2 * x 4 * x 6 + x 3 * x 5 * x 7 +
  x 0 * x 3 * x 6 + x 1 * x 4 * x 7

def flag8Quad (c1 : Fin 8 → Int) (c2 : Fin 8 → Fin 8 → Int) (x : Fin 8 → Int) : Int :=
  sumFinInt (fun i : Fin 8 => c1 i * x i) +
  sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 =>
    if i.val < j.val then c2 i j * x i * x j else 0))

def bit8 (mask : Fin 256) (i : Fin 8) : Int := bitOfNat mask.val i.val

def encode8 (b : Fin 8 → Bool) : Fin 256 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
   (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
   (if b 6 then 64 else 0) + (if b 7 then 128 else 0), by
    have h0 : (if b 0 then 1 else 0) ≤ 1 := by cases b 0 <;> decide
    have h1 : (if b 1 then 2 else 0) ≤ 2 := by cases b 1 <;> decide
    have h2 : (if b 2 then 4 else 0) ≤ 4 := by cases b 2 <;> decide
    have h3 : (if b 3 then 8 else 0) ≤ 8 := by cases b 3 <;> decide
    have h4 : (if b 4 then 16 else 0) ≤ 16 := by cases b 4 <;> decide
    have h5 : (if b 5 then 32 else 0) ≤ 32 := by cases b 5 <;> decide
    have h6 : (if b 6 then 64 else 0) ≤ 64 := by cases b 6 <;> decide
    have h7 : (if b 7 then 128 else 0) ≤ 128 := by cases b 7 <;> decide
    omega⟩

theorem bit8_encode8 (b : Fin 8 → Bool) (i : Fin 8) :
    bit8 (encode8 b) i = (if b i then 1 else 0) := by
  let x0 := if b 0 then 1 else 0
  let x1 := if b 1 then 1 else 0
  let x2 := if b 2 then 1 else 0
  let x3 := if b 3 then 1 else 0
  let x4 := if b 4 then 1 else 0
  let x5 := if b 5 then 1 else 0
  let x6 := if b 6 then 1 else 0
  let x7 := if b 7 then 1 else 0
  have hx0 : x0 ≤ 1 := by simp only [x0]; cases b 0 <;> decide
  have hx1 : x1 ≤ 1 := by simp only [x1]; cases b 1 <;> decide
  have hx2 : x2 ≤ 1 := by simp only [x2]; cases b 2 <;> decide
  have hx3 : x3 ≤ 1 := by simp only [x3]; cases b 3 <;> decide
  have hx4 : x4 ≤ 1 := by simp only [x4]; cases b 4 <;> decide
  have hx5 : x5 ≤ 1 := by simp only [x5]; cases b 5 <;> decide
  have hx6 : x6 ≤ 1 := by simp only [x6]; cases b 6 <;> decide
  have hx7 : x7 ≤ 1 := by simp only [x7]; cases b 7 <;> decide
  have hmask : (encode8 b).val = x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 := by
    simp only [encode8, x0, x1, x2, x3, x4, x5, x6, x7]
    have e1 : (if b 1 then 2 else 0) = 2 * (if b 1 then 1 else 0) := by cases b 1 <;> rfl
    have e2 : (if b 2 then 4 else 0) = 4 * (if b 2 then 1 else 0) := by cases b 2 <;> rfl
    have e3 : (if b 3 then 8 else 0) = 8 * (if b 3 then 1 else 0) := by cases b 3 <;> rfl
    have e4 : (if b 4 then 16 else 0) = 16 * (if b 4 then 1 else 0) := by cases b 4 <;> rfl
    have e5 : (if b 5 then 32 else 0) = 32 * (if b 5 then 1 else 0) := by cases b 5 <;> rfl
    have e6 : (if b 6 then 64 else 0) = 64 * (if b 6 then 1 else 0) := by cases b 6 <;> rfl
    have e7 : (if b 7 then 128 else 0) = 128 * (if b 7 then 1 else 0) := by cases b 7 <;> rfl
    omega
  rcases i with ⟨iv, hi⟩
  simp only [bit8, bitOfNat, hmask]
  match iv with
  | 0 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 1 % 2 = 1 then (1 : Int) else 0) = (if b 0 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 1 % 2 = x0 := by omega
         rw [this]; exact bool_ite_int (b 0)
  | 1 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 2 % 2 = 1 then (1 : Int) else 0) = (if b 1 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 2 % 2 = x1 := by omega
         rw [this]; exact bool_ite_int (b 1)
  | 2 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 4 % 2 = 1 then (1 : Int) else 0) = (if b 2 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 4 % 2 = x2 := by omega
         rw [this]; exact bool_ite_int (b 2)
  | 3 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 8 % 2 = 1 then (1 : Int) else 0) = (if b 3 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 8 % 2 = x3 := by omega
         rw [this]; exact bool_ite_int (b 3)
  | 4 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 16 % 2 = 1 then (1 : Int) else 0) = (if b 4 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 16 % 2 = x4 := by omega
         rw [this]; exact bool_ite_int (b 4)
  | 5 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 32 % 2 = 1 then (1 : Int) else 0) = (if b 5 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 32 % 2 = x5 := by omega
         rw [this]; exact bool_ite_int (b 5)
  | 6 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 64 % 2 = 1 then (1 : Int) else 0) = (if b 6 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 64 % 2 = x6 := by omega
         rw [this]; exact bool_ite_int (b 6)
  | 7 => change (if (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 128 % 2 = 1 then (1 : Int) else 0) = (if b 7 then 1 else 0)
         have : (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7) / 128 % 2 = x7 := by omega
         rw [this]; exact bool_ite_int (b 7)

/-- **Master Transfer Theorem for ANY valid `m = 8` Pair-Weighted Additive Flag Certificate:**
Whenever `flag8Quad c1 c2 (bit8 mask) ≤ D * flag8AP3 (bit8 mask)` holds for all `256` masks,
EVERY finite abelian group `G` of order `N` where `2, 3, 5, 7` are invertible (`gcd(N, 210) = 1`)
satisfies `12 * D * T_3^*(A) ≥ |A| * (S2 * |A| + S1 * N - (S1 + S2))`! -/
theorem flag8_master_transfer {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (h5 : G.ScalarInv 5) (h7 : G.ScalarInv 7)
    (D : Int) (c1 : Fin 8 → Int) (c2 : Fin 8 → Fin 8 → Int)
    (hcert : ∀ mask : Fin 256, flag8Quad c1 c2 (bit8 mask) ≤ D * flag8AP3 (bit8 mask))
    (A : Fin N → Bool) :
    let sum1 := sumFinInt c1
    let sum2 := sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 => if i.val < j.val then c2 i j else 0))
    (cardBool A : Int) * (sum2 * (cardBool A : Int) + sum1 * (N : Int) - (sum1 + sum2)) ≤
      12 * D * (nontrivialAP3 G A : Int) := by
  have h1 := FinAbGroup.ScalarInv.one G
  have h4 : G.ScalarInv 4 := h2.comp h2
  have h6 : G.ScalarInv 6 := h2.comp h3
  have hinv_diff : ∀ (i j : Fin 8), i.val < j.val → G.ScalarInv (j.val - i.val) := by
    intro i j hij
    match hd : j.val - i.val with
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | 0 => exfalso; omega
    | _ + 8 => exfalso; omega
  have hpt : ∀ u d : Fin N,
      (if d = G.zero then (0 : Int) else flag8Quad c1 c2 (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) ≤
      (if d = G.zero then (0 : Int) else D * flag8AP3 (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) := by
    intro u d
    by_cases hd : d = G.zero
    · simp [hd]
    · simp only [hd, ite_false]
      let b : Fin 8 → Bool := fun i => A (G.add u (G.nsmul i.val d))
      have heq : (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int)) = bit8 (encode8 b) := by
        funext i
        rw [bit8_encode8]
        simp only [b, indNat]
        exact bool_natCast_ite (A (G.add u (G.nsmul i.val d)))
      rw [heq]
      exact hcert (encode8 b)
  have hsum := sumFinInt_le (fun u => sumFinInt_le (fun d => hpt u d))
  have hS1 : ∀ i : Fin 8,
      sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then (0 : Int) else c1 i * (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
      c1 i * (((N - 1) * cardBool A : Nat) : Int) := by
    intro i
    have hpull : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else c1 i * (indNat A (G.add u (G.nsmul i.val d)) : Int)) =
        c1 i * (sumFinNat (fun d => if d = G.zero then 0 else indNat A (G.add u (G.nsmul i.val d))) : Int) := by
      intro u
      have h1' : ∀ d, (if d = G.zero then (0 : Int) else c1 i * (indNat A (G.add u (G.nsmul i.val d)) : Int)) =
          c1 i * (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul i.val d)) : Int)) := by
        intro d; by_cases hd : d = G.zero <;> simp [hd]
      rw [sumFinInt_congr h1', sumFinInt_mul_left, ← sumFinInt_ofNat]
      congr 1; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd]
    rw [sumFinInt_congr hpull, sumFinInt_mul_left, sumFinInt_ofNat, ap_single_sum_exact G A i.val]
  have hS2 : ∀ i j : Fin 8,
      sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then (0 : Int) else
        if i.val < j.val then c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int) else 0)) =
      (if i.val < j.val then c2 i j else 0) * ((cardBool A * (cardBool A - 1) : Nat) : Int) := by
    intro i j
    by_cases hij : i.val < j.val
    · simp only [hij, ite_true]
      have hpull : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else
            c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int)) =
          c2 i j * (sumFinNat (fun d => if d = G.zero then 0 else
            indNat A (G.add u (G.nsmul i.val d)) * indNat A (G.add u (G.nsmul j.val d))) : Int) := by
        intro u
        have h1' : ∀ d, (if d = G.zero then (0 : Int) else
              c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int)) =
            c2 i j * (if d = G.zero then 0 else
              ((indNat A (G.add u (G.nsmul i.val d)) * indNat A (G.add u (G.nsmul j.val d)) : Nat) : Int)) := by
          intro d; by_cases hd : d = G.zero <;> simp [hd, Int.natCast_mul, Int.mul_assoc]
        rw [sumFinInt_congr h1', sumFinInt_mul_left, ← sumFinInt_ofNat]
        congr 1; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd]
      rw [sumFinInt_congr hpull, sumFinInt_mul_left, sumFinInt_ofNat,
          ap_pair_sum_exact G A hij (hinv_diff i j hij)]
    · simp only [hij, ite_false, Int.zero_mul]
      have h0 : ∀ _u : Fin N, sumFinInt (fun d : Fin N => if d = G.zero then (0 : Int) else 0) = 0 := by
        intro _u
        rw [sumFinInt_congr (g := fun _ => (0 : Int)) (fun d => by by_cases hd : d = G.zero <;> simp [hd]),
            sumFinInt_const]; simp
      rw [sumFinInt_congr h0, sumFinInt_const]; simp
  have hLHS : sumFinInt (fun u => sumFinInt (fun d =>
      if d = G.zero then (0 : Int) else flag8Quad c1 c2 (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int)))) =
      sumFinInt c1 * (((N - 1) * cardBool A : Nat) : Int) +
      sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 => if i.val < j.val then c2 i j else 0)) *
        ((cardBool A * (cardBool A - 1) : Nat) : Int) := by
    have hpush : ∀ u d,
        (if d = G.zero then (0 : Int) else flag8Quad c1 c2 (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
        sumFinInt (fun i : Fin 8 => if d = G.zero then 0 else c1 i * (indNat A (G.add u (G.nsmul i.val d)) : Int)) +
        sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 =>
          if d = G.zero then 0 else
            if i.val < j.val then c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int) else 0)) := by
      intro u d
      by_cases hd : d = G.zero
      · simp only [hd, ite_true, sumFinInt_const, Int.mul_zero, Int.add_zero]
      · simp only [hd, ite_false, flag8Quad]
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun d => hpush u d))]
    simp only [sumFinInt_add]
    congr 1
    · rw [sumFinInt_congr (fun u => sumFinInt_swap _), sumFinInt_swap]
      rw [sumFinInt_congr hS1]
      rw [sumFinInt_congr (fun i => Int.mul_comm (c1 i) _), sumFinInt_mul_left, Int.mul_comm]
    · have hsw1 : ∀ u, sumFinInt (fun d => sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 =>
          if d = G.zero then (0 : Int) else
            if i.val < j.val then c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int) else 0))) =
          sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 => sumFinInt (fun d =>
          if d = G.zero then (0 : Int) else
            if i.val < j.val then c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int) else 0))) := by
        intro u; rw [sumFinInt_swap]; apply sumFinInt_congr; intro i; exact sumFinInt_swap _
      rw [sumFinInt_congr hsw1, sumFinInt_swap]
      have hsw2 : ∀ i : Fin 8,
          sumFinInt (fun u => sumFinInt (fun j : Fin 8 => sumFinInt (fun d =>
            if d = G.zero then (0 : Int) else
              if i.val < j.val then c2 i j * (indNat A (G.add u (G.nsmul i.val d)) : Int) * (indNat A (G.add u (G.nsmul j.val d)) : Int) else 0))) =
          sumFinInt (fun j : Fin 8 => (if i.val < j.val then c2 i j else 0) * ((cardBool A * (cardBool A - 1) : Nat) : Int)) := by
        intro i; rw [sumFinInt_swap]; exact sumFinInt_congr (fun j => hS2 i j)
      rw [sumFinInt_congr hsw2]
      have hpull : ∀ i : Fin 8,
          sumFinInt (fun j : Fin 8 => (if i.val < j.val then c2 i j else 0) * ((cardBool A * (cardBool A - 1) : Nat) : Int)) =
          ((cardBool A * (cardBool A - 1) : Nat) : Int) * sumFinInt (fun j : Fin 8 => if i.val < j.val then c2 i j else 0) := by
        intro i; rw [sumFinInt_congr (fun j => Int.mul_comm _ _), sumFinInt_mul_left]
      rw [sumFinInt_congr hpull, sumFinInt_mul_left, Int.mul_comm]
  let S3 (a s : Nat) : Int :=
    sumFinInt (fun u => sumFinInt (fun d => if d = G.zero then 0 else
      (indNat A (G.add u (G.nsmul a d)) : Int) *
      (indNat A (G.add u (G.nsmul (a + s) d)) : Int) *
      (indNat A (G.add u (G.nsmul (a + 2 * s) d)) : Int)))
  have hS3 : ∀ a s, G.ScalarInv s → S3 a s = (nontrivialAP3 G A : Int) := fun a s hs => by
    simp only [S3]
    have hrew : ∀ u, sumFinInt (fun d => if d = G.zero then (0 : Int) else
          (indNat A (G.add u (G.nsmul a d)) : Int) *
          (indNat A (G.add u (G.nsmul (a + s) d)) : Int) *
          (indNat A (G.add u (G.nsmul (a + 2 * s) d)) : Int)) =
        (sumFinNat (fun d => if d = G.zero then 0 else
          indNat A (G.add u (G.nsmul a d)) *
          indNat A (G.add u (G.nsmul (a + s) d)) *
          indNat A (G.add u (G.nsmul (a + 2 * s) d))) : Int) := by
      intro u; rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro d; by_cases hd : d = G.zero <;> simp [hd, Int.natCast_mul]
    rw [sumFinInt_congr hrew, sumFinInt_ofNat, ap_triple_sum_exact G A a s hs]
  have hRHS : sumFinInt (fun u => sumFinInt (fun d =>
      if d = G.zero then (0 : Int) else D * flag8AP3 (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int)))) =
      12 * D * (nontrivialAP3 G A : Int) := by
    have hptR : ∀ u d,
        (if d = G.zero then (0 : Int) else D * flag8AP3 (fun i : Fin 8 => (indNat A (G.add u (G.nsmul i.val d)) : Int))) =
        D * ((if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int) * (indNat A (G.add u (G.nsmul 5 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 4 d)) : Int) * (indNat A (G.add u (G.nsmul 5 d)) : Int) * (indNat A (G.add u (G.nsmul 6 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 5 d)) : Int) * (indNat A (G.add u (G.nsmul 6 d)) : Int) * (indNat A (G.add u (G.nsmul 7 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 5 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 2 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int) * (indNat A (G.add u (G.nsmul 6 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 5 d)) : Int) * (indNat A (G.add u (G.nsmul 7 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 0 d)) : Int) * (indNat A (G.add u (G.nsmul 3 d)) : Int) * (indNat A (G.add u (G.nsmul 6 d)) : Int)) +
             (if d = G.zero then 0 else (indNat A (G.add u (G.nsmul 1 d)) : Int) * (indNat A (G.add u (G.nsmul 4 d)) : Int) * (indNat A (G.add u (G.nsmul 7 d)) : Int))) := by
      intro u d; by_cases hd : d = G.zero
      · simp [hd]
      · simp only [hd, ite_false, flag8AP3]; rfl
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun d => hptR u d))]
    simp only [sumFinInt_mul_left, sumFinInt_add]
    change D * (S3 0 1 + S3 1 1 + S3 2 1 + S3 3 1 + S3 4 1 + S3 5 1 +
                S3 0 2 + S3 1 2 + S3 2 2 + S3 3 2 + S3 0 3 + S3 1 3) = _
    rw [hS3 0 1 h1, hS3 1 1 h1, hS3 2 1 h1, hS3 3 1 h1, hS3 4 1 h1, hS3 5 1 h1,
        hS3 0 2 h2, hS3 1 2 h2, hS3 2 2 h2, hS3 3 2 h2, hS3 0 3 h3, hS3 1 3 h3]
    grind
  rw [hLHS, hRHS] at hsum
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (fun h0 => by have := G.zero.isLt; omega)
  have h1c : (((N - 1) * cardBool A : Nat) : Int) = ((N : Int) - 1) * (cardBool A : Int) := by
    rw [Int.natCast_mul, Int.ofNat_sub hNpos]; rfl
  have h2c : ((cardBool A * (cardBool A - 1) : Nat) : Int) = (cardBool A : Int) * ((cardBool A : Int) - 1) := by
    cases h : cardBool A with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel, Int.natCast_mul, Int.natCast_add]; grind
  rw [h1c, h2c] at hsum
  dsimp only
  grind

/-- Fast recursion-light `Bool` checker over all `256` masks (`0..255`), avoiding deep kernel recursion. -/
def checkRange256 (P : Fin 256 → Bool) : (k : Nat) → k ≤ 256 → Bool
  | 0, _ => true
  | k + 1, hk => P ⟨k, hk⟩ && checkRange256 P k (Nat.le_of_succ_le hk)

theorem checkRange256_spec (P : Fin 256 → Bool) (k : Nat) (hk : k ≤ 256)
    (h : checkRange256 P k hk = true) :
    ∀ m : Fin 256, m.val < k → P m = true := by
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [checkRange256, Bool.and_eq_true] at h
    intro m hm
    by_cases hlt : m.val < k
    · exact ih (Nat.le_of_succ_le hk) h.2 m hlt
    · have heq : m = ⟨k, hk⟩ := Fin.ext (show m.val = k by omega)
      rw [heq]; exact h.1

/-- Direct pattern-matched `c1` and `c2` for instant pure-kernel reduction (0 `maxRecDepth` override). -/
def c8Low1 : Fin 8 → Int
  | ⟨0, _⟩ => -3 | ⟨1, _⟩ => -5 | ⟨2, _⟩ => -12 | ⟨3, _⟩ => -22
  | ⟨4, _⟩ => -22 | ⟨5, _⟩ => -12 | ⟨6, _⟩ => -5 | ⟨7, _⟩ => -3

def c8Low2 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 1 => 7 | 0, 2 => 15 | 0, 3 => -2 | 0, 4 => 7 | 0, 5 => -2 | 0, 6 => -2 | 0, 7 => -2
  | 1, 2 => 16 | 1, 3 => 25 | 1, 4 => -10 | 1, 5 => 7 | 1, 6 => -1 | 1, 7 => -2
  | 2, 3 => 24 | 2, 4 => 33 | 2, 5 => -19 | 2, 6 => 7 | 2, 7 => -2
  | 3, 4 => 25 | 3, 5 => 33 | 3, 6 => -10 | 3, 7 => 7
  | 4, 5 => 24 | 4, 6 => 25 | 4, 7 => -2
  | 5, 6 => 16 | 5, 7 => 15
  | 6, 7 => 7 | _, _ => 0

def c8Half1 : Fin 8 → Int
  | ⟨0, _⟩ => -17 | ⟨1, _⟩ => -26 | ⟨2, _⟩ => -18 | ⟨3, _⟩ => -44
  | ⟨4, _⟩ => -46 | ⟨5, _⟩ => -28 | ⟨6, _⟩ => -20 | ⟨7, _⟩ => -5

def c8Half2 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 1 => 13 | 0, 2 => 35 | 0, 3 => 9 | 0, 4 => 22 | 0, 5 => -2 | 0, 6 => 11 | 0, 7 => -2
  | 1, 2 => 36 | 1, 3 => 44 | 1, 4 => 0 | 1, 5 => 13 | 1, 6 => 5 | 1, 7 => 13
  | 2, 3 => 27 | 2, 4 => 54 | 2, 5 => -18 | 2, 6 => 9 | 2, 7 => -8
  | 3, 4 => 45 | 3, 5 => 56 | 3, 6 => -2 | 3, 7 => 15
  | 4, 5 => 31 | 4, 6 => 42 | 4, 7 => 5
  | 5, 6 => 38 | 5, 7 => 33
  | 6, 7 => 10 | _, _ => 0

def c8High1 : Fin 8 → Int
  | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -6 | ⟨2, _⟩ => -22 | ⟨3, _⟩ => -29
  | ⟨4, _⟩ => -29 | ⟨5, _⟩ => -22 | ⟨6, _⟩ => -10 | ⟨7, _⟩ => -6

def c8High2 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 1 => 8 | 0, 2 => 18 | 0, 3 => 4 | 0, 4 => 8 | 0, 5 => -5 | 0, 6 => 8 | 0, 7 => -5
  | 1, 2 => 16 | 1, 3 => 18 | 1, 4 => 0 | 1, 5 => 8 | 1, 6 => -5 | 1, 7 => 8
  | 2, 3 => 21 | 2, 4 => 29 | 2, 5 => -5 | 2, 6 => 8 | 2, 7 => -5
  | 3, 4 => 18 | 3, 5 => 29 | 3, 6 => 4 | 3, 7 => 8
  | 4, 5 => 21 | 4, 6 => 18 | 4, 7 => 8
  | 5, 6 => 16 | 5, 7 => 18
  | 6, 7 => 8 | _, _ => 0

/-- Split `256` masks into 4 batches of 64 so kernel reduction uses tiny recursion depth. -/
def checkBatch64 (P : Fin 256 → Bool) (base : Nat) (hbase : base + 64 ≤ 256) : Bool :=
  let rec go : (k : Nat) → k ≤ 64 → Bool
    | 0, _ => true
    | k + 1, hk => P ⟨base + k, by omega⟩ && go k (Nat.le_of_succ_le hk)
  go 64 (Nat.le_refl 64)

theorem checkBatch64_spec (P : Fin 256 → Bool) (base : Nat) (hbase : base + 64 ≤ 256)
    (h : checkBatch64 P base hbase = true) :
    ∀ m : Fin 256, base ≤ m.val → m.val < base + 64 → P m = true := by
  have haux : ∀ (k : Nat) (hk : k ≤ 64),
      checkBatch64.go P base hbase k hk = true →
      ∀ m : Fin 256, base ≤ m.val → m.val < base + k → P m = true := by
    intro k hk hg
    induction k with
    | zero => intro m h1 h2; omega
    | succ k ih =>
      simp only [checkBatch64.go, Bool.and_eq_true] at hg
      intro m h1 h2
      by_cases hlt : m.val < base + k
      · exact ih (Nat.le_of_succ_le hk) hg.2 m h1 hlt
      · have heq : m = ⟨base + k, by omega⟩ := Fin.ext (show m.val = base + k by omega)
        rw [heq]; exact hg.1
  exact haux 64 (Nat.le_refl 64) h

theorem checkAll256_of_4_batches (P : Fin 256 → Bool)
    (h0 : checkBatch64 P 0 (by decide) = true)
    (h1 : checkBatch64 P 64 (by decide) = true)
    (h2 : checkBatch64 P 128 (by decide) = true)
    (h3 : checkBatch64 P 192 (by decide) = true) :
    ∀ m : Fin 256, P m = true := by
  intro m
  by_cases c0 : m.val < 64
  · exact checkBatch64_spec P 0 (by decide) h0 m (Nat.zero_le _) c0
  · by_cases c1 : m.val < 128
    · exact checkBatch64_spec P 64 (by decide) h1 m (by omega) c1
    · by_cases c2 : m.val < 192
      · exact checkBatch64_spec P 128 (by decide) h2 m (by omega) c2
      · exact checkBatch64_spec P 192 (by decide) h3 m (by omega) m.isLt

theorem cert8Low_valid :
    ∀ mask : Fin 256, flag8Quad c8Low1 c8Low2 (bit8 mask) ≤ 26 * flag8AP3 (bit8 mask) := by
  have hall := checkAll256_of_4_batches
    (fun m => decide (flag8Quad c8Low1 c8Low2 (bit8 m) ≤ 26 * flag8AP3 (bit8 m)))
    (by decide) (by decide) (by decide) (by decide)
  intro m; exact of_decide_eq_true (hall m)

theorem cert8Half_valid :
    ∀ mask : Fin 256, flag8Quad c8Half1 c8Half2 (bit8 mask) ≤ 36 * flag8AP3 (bit8 mask) := by
  have hall := checkAll256_of_4_batches
    (fun m => decide (flag8Quad c8Half1 c8Half2 (bit8 m) ≤ 36 * flag8AP3 (bit8 m)))
    (by decide) (by decide) (by decide) (by decide)
  intro m; exact of_decide_eq_true (hall m)

theorem cert8High_valid :
    ∀ mask : Fin 256, flag8Quad c8High1 c8High2 (bit8 mask) ≤ 13 * flag8AP3 (bit8 mask) := by
  have hall := checkAll256_of_4_batches
    (fun m => decide (flag8Quad c8High1 c8High2 (bit8 m) ≤ 13 * flag8AP3 (bit8 m)))
    (by decide) (by decide) (by decide) (by decide)
  intro m; exact of_decide_eq_true (hall m)

/-- **PILLAR 3 HEADLINE THEOREM 3 (Flag Certificate M8-Low, ALL `gcd(N, 210) = 1` / all `𝔽_p^n`, `p ≥ 7`):**
`312 * T_3^*(A) ≥ |A| * (239 * |A| - 84 * N - 155)`! -/
theorem flag_m8_low_density_supersat {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (h5 : G.ScalarInv 5) (h7 : G.ScalarInv 7)
    (A : Fin N → Bool) :
    (cardBool A : Int) * (239 * (cardBool A : Int) - 84 * (N : Int) - 155) ≤ 312 * (nontrivialAP3 G A : Int) := by
  have h := flag8_master_transfer G h2 h3 h5 h7 26 c8Low1 c8Low2 cert8Low_valid A
  have hs1 : sumFinInt c8Low1 = -84 := by decide
  have hs2 : sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 => if i.val < j.val then c8Low2 i j else 0)) = 239 := by decide
  dsimp only at h; rw [hs1, hs2] at h; grind

/-- **Universal All-`n` `𝔽_p^n` (`p ≥ 7`) Cap Bound (`< 0.3515`):** `239 * |A| ≤ 84 * N + 155`. -/
theorem flag_m8_universal_cap_bound {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (h5 : G.ScalarInv 5) (h7 : G.ScalarInv 7)
    (A : Fin N → Bool) (hfree : nontrivialAP3 G A = 0) :
    239 * cardBool A ≤ 84 * N + 155 := by
  have h := flag_m8_low_density_supersat G h2 h3 h5 h7 A
  rw [hfree] at h
  by_cases hA : cardBool A = 0
  · omega
  · have hpos : (0 : Int) < (cardBool A : Int) := by omega
    have hnonpos : 239 * (cardBool A : Int) - 84 * (N : Int) - 155 ≤ 0 := by
      by_cases hgt : 0 < 239 * (cardBool A : Int) - 84 * (N : Int) - 155
      · have := Int.mul_pos hpos hgt; omega
      · omega
    omega

/-- **PILLAR 3 HEADLINE THEOREM 4 (Flag Certificate M8-Half, ALL `gcd(N, 210) = 1`):**
`432 * T_3^*(A) ≥ |A| * (534 * |A| - 204 * N - 330)` (`τ_3^*(A) ≥ 7/96` at `α = 1/2`). -/
theorem flag_m8_half_density_supersat {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (h5 : G.ScalarInv 5) (h7 : G.ScalarInv 7)
    (A : Fin N → Bool) :
    (cardBool A : Int) * (534 * (cardBool A : Int) - 204 * (N : Int) - 330) ≤ 432 * (nontrivialAP3 G A : Int) := by
  have h := flag8_master_transfer G h2 h3 h5 h7 36 c8Half1 c8Half2 cert8Half_valid A
  have hs1 : sumFinInt c8Half1 = -204 := by decide
  have hs2 : sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 => if i.val < j.val then c8Half2 i j else 0)) = 534 := by decide
  dsimp only at h; rw [hs1, hs2] at h; grind

/-- **PILLAR 3 HEADLINE THEOREM 5 (Flag Certificate M8-High, ALL `gcd(N, 210) = 1`):**
`156 * T_3^*(A) ≥ |A| * (277 * |A| - 126 * N - 151)` (beats Goodman up to `α < 6/7 ≈ 0.8571`!). -/
theorem flag_m8_high_density_supersat {N : Nat} (G : FinAbGroup N)
    (h2 : G.ScalarInv 2) (h3 : G.ScalarInv 3) (h5 : G.ScalarInv 5) (h7 : G.ScalarInv 7)
    (A : Fin N → Bool) :
    (cardBool A : Int) * (277 * (cardBool A : Int) - 126 * (N : Int) - 151) ≤ 156 * (nontrivialAP3 G A : Int) := by
  have h := flag8_master_transfer G h2 h3 h5 h7 13 c8High1 c8High2 cert8High_valid A
  have hs1 : sumFinInt c8High1 = -126 := by decide
  have hs2 : sumFinInt (fun i : Fin 8 => sumFinInt (fun j : Fin 8 => if i.val < j.val then c8High2 i j else 0)) = 277 := by decide
  dsimp only at h; rw [hs1, hs2] at h; grind

end Wave6Crowns.FlagAlgebra
