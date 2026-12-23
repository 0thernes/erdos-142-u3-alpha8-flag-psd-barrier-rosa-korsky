-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Wave6Crowns.FpCore

/-!
# `Wave6Crowns.FpKernelDuality` — Zero-Mathlib Finite-Field Vector Sums & Exact All-`(k, n)` Kernel Duality

Pure-`Nat` / pure-`Fin p` linear-algebra engine proving:
1. Exact finite sums over `Vec p n := Fin n → Fin p` (`sumVec`), constant/add/scale/swap/coordinate-insertion laws.
2. **Exact 4-Tuple Product-Power Factorization** (`sumVec4_prod_pow`):
   `∑_{x, y, v, w ∈ 𝔽_p^m} ∏_{i < m} f(x_i, y_i, v_i, w_i) = (∑_{a,b,c,d ∈ 𝔽_p} f(a,b,c,d))^m`.
3. **All-`(k, n)` Exact Finite-Field Kernel Duality Theorem (`fp_kernel_duality`):**
   For EVERY prime `p`, EVERY `k, n : Nat`, and EVERY `k × n` matrix `M : Fin k → Fin n → Fin p`:
   `p ^ k * countKer p M = p ^ n * countLeftKer p M`!
   Proved purely by finite-field Gaussian elimination (induction on `k`, ZERO complex numbers,
   ZERO roots of unity, ZERO Mathlib!).
-/

namespace Wave6Crowns.FpKernel

open Wave6Crowns

/-- Prepend an element `a` to a vector `v : Fin n → α` (zero-Mathlib `Fin.cons`). -/
def vecCons {α : Type} {n : Nat} (a : α) (v : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases a v i

@[simp] theorem vecCons_zero {α : Type} {n : Nat} (a : α) (v : Fin n → α) :
    vecCons a v 0 = a := rfl

@[simp] theorem vecCons_succ {α : Type} {n : Nat} (a : α) (v : Fin n → α) (i : Fin n) :
    vecCons a v i.succ = v i := rfl

/-- Product of `f : Fin m → Nat`. -/
def prodFinNat : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 1
  | m + 1, f => prodFinNat (fun i : Fin m => f i.castSucc) * f (Fin.last m)

theorem prodFinNat_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    prodFinNat f = prodFinNat g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prodFinNat, ih (fun i => h i.castSucc), h (Fin.last m)]

theorem prodFinNat_cons {m : Nat} (a : Nat) (f : Fin m → Nat) :
    prodFinNat (vecCons a f) = a * prodFinNat f := by
  induction m with
  | zero => simp [prodFinNat, vecCons]
  | succ m ih =>
    change prodFinNat (fun i : Fin (m + 1) => vecCons a f i.castSucc) * vecCons a f (Fin.last (m + 1)) =
      a * (prodFinNat (fun i : Fin m => f i.castSucc) * f (Fin.last m))
    have h1 : (fun i : Fin (m + 1) => vecCons a f i.castSucc) =
        vecCons a (fun i : Fin m => f i.castSucc) := by
      funext i; cases i using Fin.cases <;> rfl
    have h2 : vecCons a f (Fin.last (m + 1)) = f (Fin.last m) := rfl
    rw [h1, h2, ih, Nat.mul_assoc]

/-- Exact finite sum over all vectors `v : Fin n → Fin p` (ordered from coordinate `0`). -/
def sumVec (p : Nat) : ∀ (n : Nat), ((Fin n → Fin p) → Nat) → Nat
  | 0, F => F Fin.elim0
  | n + 1, F => sumFinNat (fun a : Fin p => sumVec p n (fun v => F (vecCons a v)))

theorem sumVec_congr (p : Nat) : ∀ (n : Nat) {F G : (Fin n → Fin p) → Nat},
    (∀ v, F v = G v) → sumVec p n F = sumVec p n G
  | 0, _, _, h => h Fin.elim0
  | n + 1, _, _, h => by
    simp only [sumVec]
    apply sumFinNat_congr; intro a
    exact sumVec_congr p n (fun v => h (vecCons a v))

theorem sumVec_const (p : Nat) : ∀ (n c : Nat), sumVec p n (fun _ => c) = p ^ n * c
  | 0, c => by simp [sumVec]
  | n + 1, c => by
    simp only [sumVec, sumVec_const p n c, sumFinNat_const, Nat.pow_succ]; grind

theorem sumVec_add (p : Nat) : ∀ (n : Nat) (F G : (Fin n → Fin p) → Nat),
    sumVec p n (fun v => F v + G v) = sumVec p n F + sumVec p n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    simp only [sumVec]
    rw [sumFinNat_congr (fun a => sumVec_add p n _ _), sumFinNat_add]

theorem sumVec_mul_left (p : Nat) : ∀ (n c : Nat) (F : (Fin n → Fin p) → Nat),
    sumVec p n (fun v => c * F v) = c * sumVec p n F
  | 0, _, _ => rfl
  | n + 1, c, F => by
    simp only [sumVec]
    rw [sumFinNat_congr (fun a => sumVec_mul_left p n c _), sumFinNat_mul_left]

theorem sumVec_le (p : Nat) : ∀ (n : Nat) {F G : (Fin n → Fin p) → Nat},
    (∀ v, F v ≤ G v) → sumVec p n F ≤ sumVec p n G
  | 0, _, _, h => h Fin.elim0
  | n + 1, _, _, h => by
    simp only [sumVec]
    apply sumFinNat_le; intro a
    exact sumVec_le p n (fun v => h (vecCons a v))

theorem sumVec_swap_fin (p : Nat) : ∀ (n m : Nat) (F : (Fin n → Fin p) → Fin m → Nat),
    sumVec p n (fun v => sumFinNat (fun j => F v j)) =
    sumFinNat (fun j => sumVec p n (fun v => F v j))
  | 0, _, _ => rfl
  | n + 1, m, F => by
    simp only [sumVec]
    rw [sumFinNat_congr (fun a => sumVec_swap_fin p n m _), sumFinNat_swap]

theorem sumVec_swap (p : Nat) : ∀ (n m : Nat) (F : (Fin n → Fin p) → (Fin m → Fin p) → Nat),
    sumVec p n (fun u => sumVec p m (fun v => F u v)) =
    sumVec p m (fun v => sumVec p n (fun u => F u v))
  | 0, _, _ => rfl
  | n + 1, m, F => by
    simp only [sumVec]
    rw [sumFinNat_congr (fun a => sumVec_swap p n m _), ← sumVec_swap_fin]

/-- Exact 4-vector product-power factorization over `(Fin m → Fin p)^4`. -/
theorem sumVec4_prod_pow (p : Nat) (f : Fin p → Fin p → Fin p → Fin p → Nat) :
    ∀ m : Nat,
      sumVec p m (fun x => sumVec p m (fun y => sumVec p m (fun v => sumVec p m (fun w =>
        prodFinNat (fun i : Fin m => f (x i) (y i) (v i) (w i)))))) =
      (sumFinNat (fun a => sumFinNat (fun b => sumFinNat (fun c => sumFinNat (fun d => f a b c d))))) ^ m
  | 0 => by simp [sumVec, prodFinNat]
  | m + 1 => by
    simp only [sumVec]
    -- Pull `a, b, c, d` out to the front via `sumVec_swap_fin`!
    have hpull1 : ∀ a : Fin p,
        sumVec p m (fun x => sumFinNat (fun b => sumVec p m (fun y =>
          sumFinNat (fun c => sumVec p m (fun v =>
            sumFinNat (fun d => sumVec p m (fun w =>
              prodFinNat (fun i : Fin (m + 1) =>
                f (vecCons a x i) (vecCons b y i) (vecCons c v i) (vecCons d w i))))))))) =
        sumFinNat (fun b => sumFinNat (fun c => sumFinNat (fun d =>
          f a b c d *
          sumVec p m (fun x => sumVec p m (fun y => sumVec p m (fun v => sumVec p m (fun w =>
            prodFinNat (fun i : Fin m => f (x i) (y i) (v i) (w i))))))))) := by
      intro a
      rw [sumVec_swap_fin]
      apply sumFinNat_congr; intro b
      rw [sumVec_congr p m (fun x => sumVec_swap_fin p m p _), sumVec_swap_fin]
      apply sumFinNat_congr; intro c
      rw [sumVec_congr p m (fun x => sumVec_congr p m (fun y => sumVec_swap_fin p m p _)),
          sumVec_congr p m (fun x => sumVec_swap_fin p m p _), sumVec_swap_fin]
      apply sumFinNat_congr; intro d
      have hfac : ∀ x y v w,
          prodFinNat (fun i : Fin (m + 1) =>
            f (vecCons a x i) (vecCons b y i) (vecCons c v i) (vecCons d w i)) =
          f a b c d * prodFinNat (fun i : Fin m => f (x i) (y i) (v i) (w i)) := by
        intro x y v w
        have hcons : (fun i : Fin (m + 1) =>
            f (vecCons a x i) (vecCons b y i) (vecCons c v i) (vecCons d w i)) =
            vecCons (f a b c d) (fun i : Fin m => f (x i) (y i) (v i) (w i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hcons, prodFinNat_cons]
      rw [sumVec_congr p m (fun x => sumVec_congr p m (fun y =>
          sumVec_congr p m (fun v => sumVec_congr p m (fun w => hfac x y v w)))),
          sumVec_congr p m (fun x => sumVec_congr p m (fun y =>
          sumVec_congr p m (fun v => sumVec_mul_left p m _ _))),
          sumVec_congr p m (fun x => sumVec_congr p m (fun y => sumVec_mul_left p m _ _)),
          sumVec_congr p m (fun x => sumVec_mul_left p m _ _),
          sumVec_mul_left p m _ _]
    rw [sumFinNat_congr hpull1]
    rw [sumVec4_prod_pow p f m]
    let S := sumFinNat (fun a => sumFinNat (fun b => sumFinNat (fun c => sumFinNat (fun d => f a b c d))))
    have hfactor : sumFinNat (fun a => sumFinNat (fun b => sumFinNat (fun c => sumFinNat (fun d => f a b c d * S ^ m)))) =
        S * S ^ m := by
      simp only [sumFinNat_mul_right]; rfl
    rw [hfactor, Nat.pow_succ, Nat.mul_comm]

/-- Insert coordinate `a : Fin p` at index `j0 : Fin (n + 1)` into `v : Fin n → Fin p`. -/
def insertAt {p n : Nat} (j0 : Fin (n + 1)) (a : Fin p) (v : Fin n → Fin p) : Fin (n + 1) → Fin p :=
  fun i =>
    if hlt : i.val < j0.val then v ⟨i.val, by omega⟩
    else if heq : i.val = j0.val then a
    else v ⟨i.val - 1, by omega⟩

theorem insertAt_self {p n : Nat} (j0 : Fin (n + 1)) (a : Fin p) (v : Fin n → Fin p) :
    insertAt j0 a v j0 = a := by
  simp [insertAt]

theorem insertAt_zero {p n : Nat} (a : Fin p) (v : Fin n → Fin p) :
    insertAt (0 : Fin (n + 1)) a v = vecCons a v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [insertAt, vecCons]
  | succ i' => simp [insertAt, vecCons]

theorem insertAt_succ {p n : Nat} (j0 : Fin (n + 1)) (b a : Fin p) (v : Fin n → Fin p) :
    insertAt j0.succ a (vecCons b v) = vecCons b (insertAt j0 a v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [insertAt, vecCons]
  | succ i' =>
    simp only [insertAt, vecCons_succ, Fin.val_succ]
    by_cases hlt : i'.val < j0.val
    · have hlt' : i'.val + 1 < j0.val + 1 := by omega
      simp only [hlt, hlt', dite_true]; rfl
    · by_cases heq : i'.val = j0.val
      · simp [heq]
      · have hlt' : ¬ (i'.val + 1 < j0.val + 1) := by omega
        have heq' : ¬ (i'.val + 1 = j0.val + 1) := by omega
        have hpos : i'.val ≠ 0 := by omega
        simp only [hlt, hlt', heq, heq', dite_false]
        have hsub : (⟨i'.val + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨i'.val - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp; omega)
        rw [hsub, vecCons_succ]

theorem sumVec_insertAt (p : Nat) : ∀ (n : Nat) (j0 : Fin (n + 1)) (F : (Fin (n + 1) → Fin p) → Nat),
    sumVec p (n + 1) F = sumFinNat (fun a : Fin p => sumVec p n (fun v => F (insertAt j0 a v)))
  | 0, j0, F => by
    have hj : j0 = 0 := Fin.ext (by omega)
    subst hj
    simp only [sumVec]
    apply sumFinNat_congr; intro a
    congr 1; exact (insertAt_zero a Fin.elim0).symm
  | n + 1, j0, F => by
    cases j0 using Fin.cases with
    | zero =>
      change sumFinNat (fun a : Fin p => sumVec p (n + 1) (fun v => F (vecCons a v))) =
             sumFinNat (fun a : Fin p => sumVec p (n + 1) (fun v => F (insertAt 0 a v)))
      apply sumFinNat_congr; intro a
      apply sumVec_congr; intro v
      congr 1; exact (insertAt_zero a v).symm
    | succ j0' =>
      change sumFinNat (fun b : Fin p => sumVec p (n + 1) (fun u => F (vecCons b u))) =
             sumFinNat (fun a : Fin p => sumFinNat (fun b : Fin p => sumVec p n (fun v => F (insertAt j0'.succ a (vecCons b v)))))
      have hinner : ∀ b : Fin p,
          sumVec p (n + 1) (fun u => F (vecCons b u)) =
          sumFinNat (fun a : Fin p => sumVec p n (fun v => F (insertAt j0'.succ a (vecCons b v)))) := by
        intro b
        rw [sumVec_insertAt p n j0' (fun u => F (vecCons b u))]
        apply sumFinNat_congr; intro a
        apply sumVec_congr; intro v
        rw [insertAt_succ]
      rw [sumFinNat_congr hinner, sumFinNat_swap]

/-! ## Modular `Fin p` Dot Product, Kernel Counts & Exact All-`(k, n)` Kernel Duality -/

/-- Dot product mod `p` as an `Int` (for exact divisibility by `p`). -/
def dotInt {p n : Nat} (u v : Fin n → Fin p) : Int :=
  sumFinInt (fun j : Fin n => ((u j).val : Int) * ((v j).val : Int))

theorem dotInt_vecCons {p : Nat} : ∀ (m : Nat) (x : Fin (m + 1) → Fin p) (c : Fin p) (w : Fin m → Fin p),
    dotInt x (vecCons c w) = ((x 0).val : Int) * (c.val : Int) + dotInt (fun i => x i.succ) w
  | 0, x, c, w => by simp [dotInt, sumFinInt, vecCons]
  | m + 1, x, c, w => by
    change sumFinInt (fun i : Fin (m + 1) => ((x i.castSucc).val : Int) * ((vecCons c w i.castSucc).val : Int)) +
           ((x (Fin.last (m + 1))).val : Int) * ((vecCons c w (Fin.last (m + 1))).val : Int) =
           ((x 0).val : Int) * (c.val : Int) +
           (sumFinInt (fun i : Fin m => ((x i.castSucc.succ).val : Int) * ((w i.castSucc).val : Int)) +
            ((x (Fin.last m).succ).val : Int) * ((w (Fin.last m)).val : Int))
    have h1 : (fun i : Fin (m + 1) => ((x i.castSucc).val : Int) * ((vecCons c w i.castSucc).val : Int)) =
        (fun i : Fin (m + 1) => ((x i.castSucc).val : Int) * ((vecCons c (fun j : Fin m => w j.castSucc) i).val : Int)) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [h1]
    have hih := dotInt_vecCons m (fun i => x i.castSucc) c (fun j => w j.castSucc)
    unfold dotInt at hih
    rw [hih]
    have hlast : vecCons c w (Fin.last (m + 1)) = w (Fin.last m) := rfl
    have hlast2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hsucc : ∀ j : Fin m, (j.succ).castSucc = (j.castSucc).succ := fun _ => rfl
    rw [hlast, hlast2, h0]
    have hcong : sumFinInt (fun i : Fin m => ((x i.succ.castSucc).val : Int) * ((w i.castSucc).val : Int)) =
        sumFinInt (fun i : Fin m => ((x i.castSucc.succ).val : Int) * ((w i.castSucc).val : Int)) :=
      sumFinInt_congr (fun i => by rw [hsucc])
    rw [hcong]; omega

theorem dotInt_insertAt {p n : Nat} (j0 : Fin (n + 1)) (a : Fin p) (v : Fin n → Fin p)
    (u : Fin (n + 1) → Fin p) :
    dotInt u (insertAt j0 a v) =
      ((u j0).val : Int) * (a.val : Int) +
      dotInt (fun i : Fin n => u (if i.val < j0.val then i.castSucc else i.succ)) v := by
  induction n with
  | zero =>
    have hj : j0 = 0 := Fin.ext (by omega)
    subst hj
    simp [dotInt, sumFinInt, insertAt]
  | succ n ih =>
    cases j0 using Fin.cases with
    | zero =>
      rw [insertAt_zero, dotInt_vecCons]
      congr 1
    | succ j0' =>
      have hv_eq : v = vecCons (v 0) (fun i => v i.succ) := by
        funext i; cases i using Fin.cases <;> rfl
      calc dotInt u (insertAt j0'.succ a v)
        _ = dotInt u (insertAt j0'.succ a (vecCons (v 0) (fun i => v i.succ))) := by rw [← hv_eq]
        _ = dotInt u (vecCons (v 0) (insertAt j0' a (fun i => v i.succ))) := by rw [insertAt_succ]
        _ = ((u 0).val : Int) * ((v 0).val : Int) +
            dotInt (fun i => u i.succ) (insertAt j0' a (fun i => v i.succ)) := dotInt_vecCons _ _ _ _
        _ = ((u 0).val : Int) * ((v 0).val : Int) +
            (((u j0'.succ).val : Int) * (a.val : Int) +
             dotInt (fun i : Fin n => u (if i.val < j0'.val then i.castSucc else i.succ).succ) (fun i => v i.succ)) := by
            rw [ih j0' (fun i => v i.succ) (fun i => u i.succ)]
        _ = ((u j0'.succ).val : Int) * (a.val : Int) +
            (((u 0).val : Int) * ((v 0).val : Int) +
             dotInt (fun i : Fin n => u (if i.val < j0'.val then i.castSucc else i.succ).succ) (fun i => v i.succ)) := by omega
        _ = ((u j0'.succ).val : Int) * (a.val : Int) +
            dotInt (fun i : Fin (n + 1) => u (if i.val < j0'.succ.val then i.castSucc else i.succ)) (vecCons (v 0) (fun i => v i.succ)) := by
            congr 1
            rw [dotInt_vecCons]
            have h0lt : (0 : Fin (n + 1)).val < j0'.succ.val := by simp
            have h0eq : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
            have htail : (fun i : Fin n => u (if i.succ.val < j0'.succ.val then i.succ.castSucc else i.succ.succ)) =
                (fun i : Fin n => u (if i.val < j0'.val then i.castSucc else i.succ).succ) := by
              funext i
              by_cases h : i.val < j0'.val
              · have h' : i.succ.val < j0'.succ.val := by simp [h]
                simp only [h, h', ite_true]; rfl
              · have h' : ¬ (i.succ.val < j0'.succ.val) := by simp [h]
                simp only [h, h', ite_false]
            simp only [h0lt, ite_true, h0eq, htail]
        _ = ((u j0'.succ).val : Int) * (a.val : Int) +
            dotInt (fun i : Fin (n + 1) => u (if i.val < j0'.succ.val then i.castSucc else i.succ)) v := by
            rw [← hv_eq]

/-- Right-kernel predicate `M z ≡ 0 (mod p)` for `k × n` matrix `M : Fin k → Fin n → Fin p`. -/
def inKer {p k n : Nat} (M : Fin k → Fin n → Fin p) (z : Fin n → Fin p) : Prop :=
  ∀ r : Fin k, (p : Int) ∣ dotInt (M r) z

instance {p k n : Nat} (M : Fin k → Fin n → Fin p) (z : Fin n → Fin p) :
    Decidable (inKer M z) :=
  inferInstanceAs (Decidable (∀ r : Fin k, (p : Int) ∣ dotInt (M r) z))

/-- Left-kernel predicate `a^T M ≡ 0 (mod p)` (`inKer M^T`). -/
def inLeftKer {p k n : Nat} (M : Fin k → Fin n → Fin p) (a : Fin k → Fin p) : Prop :=
  ∀ c : Fin n, (p : Int) ∣ dotInt (fun r => M r c) a

instance {p k n : Nat} (M : Fin k → Fin n → Fin p) (a : Fin k → Fin p) :
    Decidable (inLeftKer M a) :=
  inferInstanceAs (Decidable (∀ c : Fin n, (p : Int) ∣ dotInt (fun r => M r c) a))

/-- Exact right-kernel cardinality `|ker(M)|`. -/
def countKer (p : Nat) {k n : Nat} (M : Fin k → Fin n → Fin p) : Nat :=
  sumVec p n (fun z => if inKer M z then 1 else 0)

/-- Exact left-kernel cardinality `|ker(M^T)|`. -/
def countLeftKer (p : Nat) {k n : Nat} (M : Fin k → Fin n → Fin p) : Nat :=
  sumVec p k (fun a => if inLeftKer M a then 1 else 0)

/-- Unique modular root of `u * x + s ≡ 0 (mod p)` when `u : Fin p` is nonzero and `p` is prime! -/
theorem unique_linear_root_fin {p : Nat} (hp : IsPrimeNat p) (u : Fin p) (hu : u.val ≠ 0) (s : Int) :
    ∃ x0 : Fin p, ∀ x : Fin p, ((p : Int) ∣ ((u.val : Int) * (x.val : Int) + s)) ↔ x = x0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hinv := modInvFin_mul hp u hu
  let w : Int := -(((modInvFin u).val : Int) * s)
  let r : Int := ((w % (p : Int)) + (p : Int)) % (p : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (p : Int) := Int.emod_lt_of_pos _ (by omega)
  let x0 : Fin p := ⟨r.toNat, by omega⟩
  have hx0_eq : (x0.val : Int) = r := Int.toNat_of_nonneg hr_nn
  have hr_mod : (p : Int) ∣ (r - w) := by
    apply Int.dvd_of_emod_eq_zero
    simp only [r]
    rw [Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    simp
  have hinv_dvd : (p : Int) ∣ ((u.val : Int) * ((modInvFin u).val : Int) - 1) := by
    apply Int.dvd_of_emod_eq_zero
    have h1 : (((u.val * (modInvFin u).val : Nat) : Int)) % (p : Int) = 1 := by
      rw [← Int.natCast_emod, hinv]; rfl
    rw [Int.natCast_mul] at h1
    have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
    rw [Int.sub_emod, h1, h1mod]
    simp
  have hx0_sol : (p : Int) ∣ ((u.val : Int) * (x0.val : Int) + s) := by
    rw [hx0_eq]
    rcases hr_mod with ⟨t1, ht1⟩
    rcases hinv_dvd with ⟨t2, ht2⟩
    refine ⟨(u.val : Int) * t1 - t2 * s, ?_⟩
    simp only [w] at ht1
    grind
  refine ⟨x0, fun x => ⟨fun hx => ?_, fun hx => by rw [hx]; exact hx0_sol⟩⟩
  have hdiff : (p : Int) ∣ (u.val : Int) * ((x.val : Int) - (x0.val : Int)) := by
    have heq : (u.val : Int) * ((x.val : Int) - (x0.val : Int)) =
        ((u.val : Int) * (x.val : Int) + s) - ((u.val : Int) * (x0.val : Int) + s) := by grind
    rw [heq]; exact Int.dvd_sub hx hx0_sol
  have hu_ndvd : ¬ ((p : Int) ∣ (u.val : Int)) := by
    intro hd
    have hnat : p ∣ u.val := Int.ofNat_dvd.mp hd
    rcases hnat with ⟨q, hq⟩
    have hlt := u.isLt
    cases q with
    | zero => simp at hq; exact hu hq
    | succ q' => have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q'); omega
  have hdx := prime_cancel_left hp hu_ndvd hdiff
  rcases hdx with ⟨q, hq⟩
  have hqx := x.isLt
  have hqx0 := x0.isLt
  have hq0 : q = 0 := by
    by_cases hqp : q ≥ 1
    · have := Int.mul_le_mul_of_nonneg_left hqp (show (0 : Int) ≤ (p : Int) by omega); omega
    · by_cases hqn : q ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left hqn (show (0 : Int) ≤ (p : Int) by omega); omega
      · omega
  rw [hq0, Int.mul_zero] at hq
  exact Fin.ext (by omega)

/-- Helper: indicator sum over `a : Fin p` when a linear constraint fixes `a = a0` uniquely. -/
theorem sumFinNat_unique_pred {p : Nat} (P : Fin p → Prop) [DecidablePred P] (F : Fin p → Nat)
    (a0 : Fin p) (huniq : ∀ a, P a ↔ a = a0) :
    sumFinNat (fun a : Fin p => if P a then F a else 0) = F a0 := by
  have h1 : sumFinNat (fun a : Fin p => if P a then F a else 0) =
      sumFinNat (fun a : Fin p => if a = a0 then F a0 else 0) := by
    apply sumFinNat_congr; intro a
    by_cases h : a = a0
    · subst h; simp [(huniq a).mpr rfl]
    · have hnp : ¬ P a := fun hp => h ((huniq a).mp hp)
      simp [h, hnp]
  rw [h1]
  -- Reuse exact single-element sum!
  have hgen : ∀ (k : Nat) (hk : k ≤ p),
      sumFinNat (fun d : Fin k => if d.val = a0.val then F a0 else 0) =
        if a0.val < k then F a0 else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumFinNat]
    | succ k ih =>
      simp only [sumFinNat, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : a0.val < k
      · have hlt' : a0.val < k + 1 := Nat.lt_succ_of_lt hlt
        have hne : k ≠ a0.val := by omega
        simp [hlt, hlt', hne]
      · by_cases heq : k = a0.val
        · rw [← heq]
          have hlt1 : ¬ (k < k) := Nat.lt_irrefl k
          have hlt2 : k < k + 1 := Nat.lt_succ_self k
          simp [hlt1, hlt2]
        · have hlt' : ¬ (a0.val < k + 1) := by omega
          simp [hlt, hlt', heq]
  have hf := hgen p (Nat.le_refl p)
  have hlt : a0.val < p := a0.isLt
  simp only [hlt, ite_true] at hf
  calc sumFinNat (fun a : Fin p => if a = a0 then F a0 else 0)
    _ = sumFinNat (fun a : Fin p => if a.val = a0.val then F a0 else 0) := by
        apply sumFinNat_congr; intro a
        by_cases ha : a = a0
        · simp [ha]
        · have hv : a.val ≠ a0.val := fun h => ha (Fin.ext h); simp [ha, hv]
    _ = F a0 := hf

/-- Helper: reduce an `Int` modulo `p` into `Fin p` (for `0 < p`). -/
def intToFinP {p : Nat} (hp : 0 < p) (z : Int) : Fin p :=
  let r := ((z % (p : Int)) + (p : Int)) % (p : Int)
  ⟨r.toNat, by
    have hnn : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hlt : r < (p : Int) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

theorem intToFinP_modEq {p : Nat} (hp : 0 < p) (z : Int) :
    (p : Int) ∣ (((intToFinP hp z).val : Int) - z) := by
  simp only [intToFinP]
  let r := ((z % (p : Int)) + (p : Int)) % (p : Int)
  have hnn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  change (p : Int) ∣ ((r.toNat : Int) - z)
  rw [Int.toNat_of_nonneg hnn]
  apply Int.dvd_of_emod_eq_zero
  simp only [r]
  rw [Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
  simp

/-- **EXACT ALL-`(k, n)` FINITE-FIELD KERNEL DUALITY THEOREM (`fp_kernel_duality`):**
For EVERY prime `p`, EVERY `k, n : Nat`, and EVERY `k × n` matrix `M : Fin k → Fin n → Fin p`:
`p ^ k * countKer p M = p ^ n * countLeftKer p M`!
Proved purely by elementary finite-field Gaussian elimination on `k` (zero complex numbers, zero Mathlib). -/
theorem fp_kernel_duality {p : Nat} (hp : IsPrimeNat p) :
    ∀ (k n : Nat) (M : Fin k → Fin n → Fin p),
      p ^ k * countKer p M = p ^ n * countLeftKer p M
  | 0, n, M => by
    have hker : countKer p M = p ^ n := by
      unfold countKer
      have htrue : ∀ z : Fin n → Fin p, (if inKer M z then 1 else 0) = 1 := fun z => by
        have : inKer M z := fun r => Fin.elim0 r
        simp [this]
      rw [sumVec_congr p n htrue, sumVec_const, Nat.mul_one]
    have hlker : countLeftKer p M = 1 := by
      unfold countLeftKer
      simp only [sumVec]
      have : inLeftKer M Fin.elim0 := fun c => by simp [dotInt, sumFinInt]
      simp [this]
    rw [hker, hlker, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
  | k + 1, n, M => by
    have hp_pos : 0 < p := by have := hp.1; omega
    -- Check whether row `0` is identically zero or has a nonzero pivot `j0 : Fin n`!
    by_cases hzero : ∀ j : Fin n, (M 0 j).val = 0
    · -- Subcase A: row `0` is identically zero.
      let Mtail : Fin k → Fin n → Fin p := fun r c => M r.succ c
      have hker_eq : countKer p M = countKer p Mtail := by
        unfold countKer
        apply sumVec_congr; intro z
        have hiff : inKer M z ↔ inKer Mtail z := by
          constructor
          · intro h r; exact h r.succ
          · intro h r
            cases r using Fin.cases with
            | zero =>
              have h0 : dotInt (M 0) z = 0 := by
                unfold dotInt
                rw [sumFinInt_congr (g := fun _ => (0 : Int)) (fun j => by rw [hzero j]; simp),
                    sumFinInt_const]; simp
              rw [h0]; exact Int.dvd_zero _
            | succ r' => exact h r'
        by_cases hm : inKer M z
        · simp [hm, hiff.mp hm]
        · have hm' : ¬ inKer Mtail z := fun h => hm (hiff.mpr h)
          simp [hm, hm']
      have hlker_eq : countLeftKer p M = p * countLeftKer p Mtail := by
        unfold countLeftKer
        simp only [sumVec]
        have hcons : ∀ (a0 : Fin p) (a : Fin k → Fin p),
            inLeftKer M (vecCons a0 a) ↔ inLeftKer Mtail a := by
          intro a0 a
          have hdot : ∀ c : Fin n, dotInt (fun r => M r c) (vecCons a0 a) =
              dotInt (fun r => Mtail r c) a := by
            intro c
            rw [dotInt_vecCons, hzero c]
            simp [Mtail]
          constructor
          · intro h c; rw [← hdot c]; exact h c
          · intro h c; rw [hdot c]; exact h c
        have hinner : ∀ a0 : Fin p,
            sumVec p k (fun a => if inLeftKer M (vecCons a0 a) then 1 else 0) = countLeftKer p Mtail := by
          intro a0
          unfold countLeftKer
          apply sumVec_congr; intro a
          by_cases hm : inLeftKer M (vecCons a0 a)
          · simp [hm, (hcons a0 a).mp hm]
          · have hm' : ¬ inLeftKer Mtail a := fun h => hm ((hcons a0 a).mpr h)
            simp [hm, hm']
        rw [sumFinNat_congr hinner, sumFinNat_const]; rfl
      have ih := fp_kernel_duality hp k n Mtail
      rw [hker_eq, hlker_eq, Nat.pow_succ]
      grind
    · -- Subcase B: row `0` has a nonzero pivot `j0 : Fin n`!
      have hex : ∃ j0 : Fin n, (M 0 j0).val ≠ 0 := by
        by_cases he : ∃ j0 : Fin n, (M 0 j0).val ≠ 0
        · exact he
        · exfalso; apply hzero; intro j
          by_cases hj : (M 0 j).val = 0
          · exact hj
          · exfalso; exact he ⟨j, hj⟩
      rcases hex with ⟨j0, hj0⟩
      -- Since `j0 : Fin n`, `n` must be `n' + 1`!
      cases n with
      | zero => exact Fin.elim0 j0
      | succ n' =>
        -- Eliminate pivot column `j0` from rows `1..k` using `inv = modInvFin (M 0 j0)`!
        let piv := M 0 j0
        let inv := modInvFin piv
        have hinv_dvd : (p : Int) ∣ ((piv.val : Int) * (inv.val : Int) - 1) := by
          apply Int.dvd_of_emod_eq_zero
          have h1 : (((piv.val * inv.val : Nat) : Int)) % (p : Int) = 1 := by
            rw [← Int.natCast_emod, modInvFin_mul hp piv hj0]; rfl
          rw [Int.natCast_mul] at h1
          have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
          rw [Int.sub_emod, h1, h1mod]
          simp
        -- Coordinate projection `colOf : Fin n' → Fin (n' + 1)` skipping `j0`:
        let colOf : Fin n' → Fin (n' + 1) := fun c => if c.val < j0.val then c.castSucc else c.succ
        -- Reduced `k × n'` matrix `M'` obtained by Gaussian row elimination:
        let M' : Fin k → Fin n' → Fin p := fun r c =>
          intToFinP hp_pos (((M r.succ (colOf c)).val : Int) -
            ((M r.succ j0).val : Int) * (inv.val : Int) * ((M 0 (colOf c)).val : Int))
        have hM'_mod : ∀ (r : Fin k) (c : Fin n'),
            (p : Int) ∣ (((M' r c).val : Int) -
              (((M r.succ (colOf c)).val : Int) -
               ((M r.succ j0).val : Int) * (inv.val : Int) * ((M 0 (colOf c)).val : Int))) :=
          fun r c => intToFinP_modEq hp_pos _
        -- Step 1: `countKer p M = countKer p M'`!
        have hker_eq : countKer p M = countKer p M' := by
          unfold countKer
          rw [sumVec_insertAt p n' j0]
          rw [← sumVec_swap_fin]
          apply sumVec_congr; intro v
          -- Row 0 condition `(p : Int) ∣ piv * a + dot0(v)` uniquely determines `a = a0(v)`!
          let s0 : Int := dotInt (fun c => M 0 (colOf c)) v
          rcases unique_linear_root_fin hp piv hj0 s0 with ⟨a0, ha0⟩
          -- Prove: `inKer M (insertAt j0 a v) ↔ (a = a0 ∧ inKer M' v)`!
          have hiff : ∀ a : Fin p, inKer M (insertAt j0 a v) ↔ (a = a0 ∧ inKer M' v) := by
            intro a
            have hrow0 : ((p : Int) ∣ dotInt (M 0) (insertAt j0 a v)) ↔ a = a0 := by
              rw [dotInt_insertAt j0 a v (M 0)]
              exact ha0 a
            have hrow_succ : ∀ r : Fin k, a = a0 →
                (((p : Int) ∣ dotInt (M r.succ) (insertAt j0 a v)) ↔ ((p : Int) ∣ dotInt (M' r) v)) := by
              intro r ha_eq
              have h0_sol : (p : Int) ∣ ((piv.val : Int) * (a.val : Int) + s0) := (ha0 a).mpr ha_eq
              rw [dotInt_insertAt j0 a v (M r.succ)]
              -- Key Gaussian elimination congruence:
              -- `dotInt (M' r) v ≡ dotInt (M r.succ) (insertAt j0 a v) (mod p)` when `piv * a + s0 ≡ 0`!
              have hdiff : (p : Int) ∣ (dotInt (M' r) v -
                  (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v)) := by
                -- First replace `M' r c` by `M r.succ (colOf c) - M r.succ j0 * inv * M 0 (colOf c)` mod `p`:
                have hsum_mod : (p : Int) ∣ (dotInt (M' r) v -
                    (dotInt (fun c => M r.succ (colOf c)) v -
                     ((M r.succ j0).val : Int) * (inv.val : Int) * s0)) := by
                  have hlin : dotInt (M' r) v -
                      (dotInt (fun c => M r.succ (colOf c)) v -
                       ((M r.succ j0).val : Int) * (inv.val : Int) * s0) =
                      sumFinInt (fun c : Fin n' =>
                        (((M' r c).val : Int) -
                         (((M r.succ (colOf c)).val : Int) -
                          ((M r.succ j0).val : Int) * (inv.val : Int) * ((M 0 (colOf c)).val : Int))) *
                        ((v c).val : Int)) := by
                    simp only [dotInt, s0]
                    rw [← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_sub]
                    apply sumFinInt_congr; intro c; grind
                  rw [hlin]
                  -- Sum of multiples of `p` is divisible by `p`!
                  have hsum_dvd : ∀ {m : Nat} (g : Fin m → Int), (∀ i, (p : Int) ∣ g i) → (p : Int) ∣ sumFinInt g := by
                    intro m g hg
                    induction m with
                    | zero => simp [sumFinInt]
                    | succ m ihm =>
                      simp only [sumFinInt]
                      exact Int.dvd_add (ihm _ (fun i => hg i.castSucc)) (hg (Fin.last m))
                  apply hsum_dvd; intro c
                  exact Int.dvd_mul_of_dvd_left (hM'_mod r c)
                -- Next, `inv * s0 ≡ -inv * piv * a ≡ -a (mod p)`!
                have hsubst : (p : Int) ∣
                    ((dotInt (fun c => M r.succ (colOf c)) v -
                      ((M r.succ j0).val : Int) * (inv.val : Int) * s0) -
                     (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v)) := by
                  rcases h0_sol with ⟨q1, hq1⟩
                  rcases hinv_dvd with ⟨q2, hq2⟩
                  refine ⟨((M r.succ j0).val : Int) * ((a.val : Int) * q2 - (inv.val : Int) * q1), ?_⟩
                  grind
                have hcomb := Int.dvd_add hsum_mod hsubst
                have heq : (dotInt (M' r) v -
                    (dotInt (fun c => M r.succ (colOf c)) v - ((M r.succ j0).val : Int) * (inv.val : Int) * s0)) +
                    ((dotInt (fun c => M r.succ (colOf c)) v - ((M r.succ j0).val : Int) * (inv.val : Int) * s0) -
                     (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v)) =
                    dotInt (M' r) v - (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v) := by
                  omega
                rwa [heq] at hcomb
              constructor
              · intro h1
                have h2 := Int.dvd_add hdiff h1
                have heq : (dotInt (M' r) v - (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v)) +
                    (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v) = dotInt (M' r) v := by omega
                rwa [heq] at h2
              · intro h1
                have h2 := Int.dvd_sub h1 hdiff
                have heq : dotInt (M' r) v - (dotInt (M' r) v - (((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v)) =
                    ((M r.succ j0).val : Int) * (a.val : Int) + dotInt (fun c => M r.succ (colOf c)) v := by omega
                rwa [heq] at h2
            constructor
            · intro hk_in
              have ha_eq : a = a0 := hrow0.mp (hk_in 0)
              exact ⟨ha_eq, fun r => (hrow_succ r ha_eq).mp (hk_in r.succ)⟩
            · rintro ⟨ha_eq, hk'_in⟩ r
              cases r using Fin.cases with
              | zero => exact hrow0.mpr ha_eq
              | succ r' => exact (hrow_succ r' ha_eq).mpr (hk'_in r')
          -- Sum over `a : Fin p` collapses to `(if inKer M' v then 1 else 0)`!
          by_cases hv_in : inKer M' v
          · simp only [hv_in, ite_true]
            exact sumFinNat_unique_pred (fun a => inKer M (insertAt j0 a v)) (fun _ => 1) a0
              (fun a => by constructor <;> intro h; exact ((hiff a).mp h).1; exact (hiff a).mpr ⟨h, hv_in⟩)
          · simp only [hv_in, ite_false]
            rw [sumFinNat_congr (g := fun _ => 0) (fun a => by
              have hnot : ¬ inKer M (insertAt j0 a v) := fun h => hv_in ((hiff a).mp h).2
              simp [hnot]), sumFinNat_const]; simp
        -- Step 2: `countLeftKer p M = countLeftKer p M'`!
        have hlker_eq : countLeftKer p M = countLeftKer p M' := by
          unfold countLeftKer
          simp only [sumVec]
          rw [← sumVec_swap_fin]
          apply sumVec_congr; intro a
          let t0 : Int := dotInt (fun r : Fin k => M r.succ j0) a
          rcases unique_linear_root_fin hp piv hj0 t0 with ⟨b0, hb0⟩
          have hiff : ∀ b : Fin p, inLeftKer M (vecCons b a) ↔ (b = b0 ∧ inLeftKer M' a) := by
            intro b
            have hcol0 : ((p : Int) ∣ dotInt (fun r => M r j0) (vecCons b a)) ↔ b = b0 := by
              rw [dotInt_vecCons]
              exact hb0 b
            have hcol_other : ∀ c : Fin n', b = b0 →
                (((p : Int) ∣ dotInt (fun r => M r (colOf c)) (vecCons b a)) ↔
                 ((p : Int) ∣ dotInt (fun r => M' r c) a)) := by
              intro c hb_eq
              have h0_sol : (p : Int) ∣ ((piv.val : Int) * (b.val : Int) + t0) := (hb0 b).mpr hb_eq
              rw [dotInt_vecCons]
              have hdiff : (p : Int) ∣ (dotInt (fun r => M' r c) a -
                  (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a)) := by
                have hsum_mod : (p : Int) ∣ (dotInt (fun r => M' r c) a -
                    (dotInt (fun r => M r.succ (colOf c)) a -
                     ((M 0 (colOf c)).val : Int) * (inv.val : Int) * t0)) := by
                  have hlin : dotInt (fun r => M' r c) a -
                      (dotInt (fun r => M r.succ (colOf c)) a -
                       ((M 0 (colOf c)).val : Int) * (inv.val : Int) * t0) =
                      sumFinInt (fun r : Fin k =>
                        (((M' r c).val : Int) -
                         (((M r.succ (colOf c)).val : Int) -
                          ((M r.succ j0).val : Int) * (inv.val : Int) * ((M 0 (colOf c)).val : Int))) *
                        ((a r).val : Int)) := by
                    simp only [dotInt, t0]
                    rw [← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_sub]
                    apply sumFinInt_congr; intro r; grind
                  rw [hlin]
                  have hsum_dvd : ∀ {m : Nat} (g : Fin m → Int), (∀ i, (p : Int) ∣ g i) → (p : Int) ∣ sumFinInt g := by
                    intro m g hg
                    induction m with
                    | zero => simp [sumFinInt]
                    | succ m ihm =>
                      simp only [sumFinInt]
                      exact Int.dvd_add (ihm _ (fun i => hg i.castSucc)) (hg (Fin.last m))
                  apply hsum_dvd; intro r
                  exact Int.dvd_mul_of_dvd_left (hM'_mod r c)
                have hsubst : (p : Int) ∣
                    ((dotInt (fun r => M r.succ (colOf c)) a -
                      ((M 0 (colOf c)).val : Int) * (inv.val : Int) * t0) -
                     (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a)) := by
                  rcases h0_sol with ⟨q1, hq1⟩
                  rcases hinv_dvd with ⟨q2, hq2⟩
                  refine ⟨((M 0 (colOf c)).val : Int) * ((b.val : Int) * q2 - (inv.val : Int) * q1), ?_⟩
                  grind
                have hcomb := Int.dvd_add hsum_mod hsubst
                have heq : (dotInt (fun r => M' r c) a -
                    (dotInt (fun r => M r.succ (colOf c)) a - ((M 0 (colOf c)).val : Int) * (inv.val : Int) * t0)) +
                    ((dotInt (fun r => M r.succ (colOf c)) a - ((M 0 (colOf c)).val : Int) * (inv.val : Int) * t0) -
                     (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a)) =
                    dotInt (fun r => M' r c) a - (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a) := by
                  omega
                rwa [heq] at hcomb
              constructor
              · intro h1
                have h2 := Int.dvd_add hdiff h1
                have heq : (dotInt (fun r => M' r c) a - (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a)) +
                    (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a) = dotInt (fun r => M' r c) a := by omega
                rwa [heq] at h2
              · intro h1
                have h2 := Int.dvd_sub h1 hdiff
                have heq : dotInt (fun r => M' r c) a - (dotInt (fun r => M' r c) a - (((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a)) =
                    ((M 0 (colOf c)).val : Int) * (b.val : Int) + dotInt (fun r => M r.succ (colOf c)) a := by omega
                rwa [heq] at h2
            constructor
            · intro hlk
              have hb_eq : b = b0 := hcol0.mp (hlk j0)
              exact ⟨hb_eq, fun c => (hcol_other c hb_eq).mp (hlk (colOf c))⟩
            · rintro ⟨hb_eq, hlk'⟩ col
              by_cases hcj : col = j0
              · rw [hcj]; exact hcol0.mpr hb_eq
              · by_cases hlt : col.val < j0.val
                · let c' : Fin n' := ⟨col.val, by omega⟩
                  have heq_col : colOf c' = col := by
                    simp only [colOf, c', hlt, ite_true]; exact Fin.ext rfl
                  rw [← heq_col]; exact (hcol_other c' hb_eq).mpr (hlk' c')
                · have hgt : j0.val < col.val := by
                    have hne : col.val ≠ j0.val := fun h => hcj (Fin.ext h); omega
                  let c' : Fin n' := ⟨col.val - 1, by omega⟩
                  have hnot : ¬ (c'.val < j0.val) := by simp only [c']; omega
                  have heq_col : colOf c' = col := by
                    simp only [colOf, hnot, ite_false]; exact Fin.ext (by simp [c']; omega)
                  rw [← heq_col]; exact (hcol_other c' hb_eq).mpr (hlk' c')
          by_cases ha_in : inLeftKer M' a
          · simp only [ha_in, ite_true]
            exact sumFinNat_unique_pred (fun b => inLeftKer M (vecCons b a)) (fun _ => 1) b0
              (fun b => by constructor <;> intro h; exact ((hiff b).mp h).1; exact (hiff b).mpr ⟨h, ha_in⟩)
          · simp only [ha_in, ite_false]
            rw [sumFinNat_congr (g := fun _ => 0) (fun b => by
              have hnot : ¬ inLeftKer M (vecCons b a) := fun h => ha_in ((hiff b).mp h).2
              simp [hnot]), sumFinNat_const]; simp
        -- Step 3: Apply induction hypothesis to `M' : Fin k → Fin n' → Fin p` and multiply by `p`!
        have ih := fp_kernel_duality hp k n' M'
        rw [hker_eq, hlker_eq, Nat.pow_succ, Nat.pow_succ]
        grind

end Wave6Crowns.FpKernel
