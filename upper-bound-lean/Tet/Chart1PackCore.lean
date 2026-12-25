module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Tet.CholeskyNat
public import Tet.Chart1LeafCore

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Tet.CertExt2M2


@[expose] public section

namespace Tet

open scoped BigOperators

def X_MUL : Nat := 2 ^ 512
def Y_MUL : Nat := 2 ^ 9216
def U_BASE : Nat := 1 + X_MUL + Y_MUL

private lemma X_MUL_pos : 0 < X_MUL := by unfold X_MUL; positivity
private lemma Y_MUL_eq_pow18 : Y_MUL = X_MUL ^ 18 := by
  unfold X_MUL Y_MUL; rw [← pow_mul]
private lemma Y_MUL_pos : 0 < Y_MUL := by rw [Y_MUL_eq_pow18]; exact pow_pos X_MUL_pos 18


private lemma nat_div_eq_hdiv (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq_hmod (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq_hpow (a b : Nat) : Nat.pow a b = a ^ b := rfl

private lemma digit_sum_lt (B : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i < n, f i < B) → (∑ i ∈ Finset.range n, f i * B ^ i) < B ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : (∑ i ∈ Finset.range n, f i * B ^ i) < B ^ n :=
      digit_sum_lt B n f fun i hi => hf i (by omega)
    have h2 : f n ≤ B - 1 := by have := hf n (by omega); omega
    calc (∑ i ∈ Finset.range n, f i * B ^ i) + f n * B ^ n
        < B ^ n + (B - 1) * B ^ n := Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      _ = B ^ n * B := by
        have hB : 0 < B := by have := hf 0 (by omega); omega
        have : 1 + (B - 1) = B := by omega
        calc B ^ n + (B - 1) * B ^ n = (1 + (B - 1)) * B ^ n := by ring
          _ = B * B ^ n := by rw [this]
          _ = B ^ n * B := by ring

private lemma digit_sum_div_pow (B : Nat) (hB : 0 < B) :
    ∀ (k n : Nat) (f : Nat → Nat), (∀ i < n, f i < B) →
      (∑ i ∈ Finset.range n, f i * B ^ i) / B ^ k =
        ∑ j ∈ Finset.range (n - k), f (k + j) * B ^ j
  | 0, n, f, _ => by simp
  | k + 1, n, f, hf => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (∑ i ∈ Finset.range n, f i * B ^ i) / B =
          ∑ j ∈ Finset.range (n - 1), f (1 + j) * B ^ j from by
        cases n with
        | zero => simp
        | succ m =>
          rw [Finset.sum_range_succ', pow_zero, mul_one, show m + 1 - 1 = m by omega]
          have hfact : ∑ j ∈ Finset.range m, f (j + 1) * B ^ (j + 1) =
              B * ∑ j ∈ Finset.range m, f (1 + j) * B ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by
              rw [show j + 1 = 1 + j from Nat.add_comm j 1, pow_add, pow_one]; ring
          rw [hfact, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf 0 (by omega)), add_zero]]
    have hih := digit_sum_div_pow B hB k (n - 1) (fun j => f (1 + j)) (fun j hj => hf (1 + j) (by omega))
    rw [hih, show n - 1 - k = n - (k + 1) by omega]
    refine Finset.sum_congr rfl fun j _ => by congr 2; omega

private lemma digit_sum_get (B : Nat) (hB : 0 < B) (n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n, f i < B) (k : Nat) (hk : k < n) :
    ((∑ i ∈ Finset.range n, f i * B ^ i) / B ^ k) % B = f k := by
  rw [digit_sum_div_pow B hB k n f hf]
  have hlen : n - k = (n - k - 1) + 1 := by omega
  rw [hlen, Finset.sum_range_succ', pow_zero, mul_one, Nat.add_zero]
  have hfact : ∑ j ∈ Finset.range (n - k - 1), f (k + (j + 1)) * B ^ (j + 1) =
      B * ∑ j ∈ Finset.range (n - k - 1), f (k + (j + 1)) * B ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
  rw [hfact, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf k hk)]


def packRow (deg i : Nat) (c : Nat → Nat → Nat) : Nat :=
  ∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j

def packPoly (deg : Nat) (c : Nat → Nat → Nat) : Nat :=
  ∑ i ∈ Finset.range (deg + 1), packRow deg i c * Y_MUL ^ i

def evalCoeff (deg : Nat) (c : Nat → Nat → Nat) (l0 l1 l2 : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1 - i),
    (c i j : ℝ) * l0 ^ (deg - i - j) * l1 ^ i * l2 ^ j

def triSum (deg : Nat) (c : Nat → Nat → Nat) : Nat :=
  ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1 - i), c i j

def lane (p i j : Nat) : Nat :=
  Nat.mod (Nat.div (Nat.div p (Nat.pow Y_MUL i)) (Nat.pow X_MUL j)) X_MUL

private lemma lane_packPoly (deg S : Nat) (c : Nat → Nat → Nat)
    (hdeg : deg ≤ 17) (hsum : triSum deg c ≤ S) (hS : S < X_MUL)
    (i j : Nat) (hi : i ≤ deg) (hj : j ≤ deg - i) :
    lane (packPoly deg c) i j = c i j := by
  have hcell : ∀ a < deg + 1, ∀ b < deg + 1 - a, c a b < X_MUL := by
    intro a ha b hb
    have h1 : c a b ≤ ∑ k ∈ Finset.range (deg + 1 - a), c a k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
    have h2 : ∑ k ∈ Finset.range (deg + 1 - a), c a k ≤ triSum deg c :=
      Finset.single_le_sum (f := fun x => ∑ k ∈ Finset.range (deg + 1 - x), c x k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)
    omega
  have hrow_lt : ∀ a < deg + 1, packRow deg a c < Y_MUL := by
    intro a ha
    have hlt1 := digit_sum_lt X_MUL (deg + 1 - a) (c a) (hcell a ha)
    have hle2 : X_MUL ^ (deg + 1 - a) ≤ X_MUL ^ 18 :=
      Nat.pow_le_pow_right X_MUL_pos (by omega)
    rw [Y_MUL_eq_pow18]; exact lt_of_lt_of_le hlt1 hle2
  unfold lane
  simp only [nat_pow_eq_hpow, nat_div_eq_hdiv, nat_mod_eq_hmod]
  rw [packPoly,
      digit_sum_div_pow Y_MUL Y_MUL_pos i (deg + 1) (fun a => packRow deg a c) hrow_lt]
  have hlen : deg + 1 - i = (deg - i) + 1 := by omega
  rw [hlen, Finset.sum_range_succ', pow_zero, mul_one, Nat.add_zero]
  have hhi : ∑ k ∈ Finset.range (deg - i), packRow deg (i + (k + 1)) c * Y_MUL ^ (k + 1) =
      X_MUL ^ j * (X_MUL * ((X_MUL ^ (17 - j)) * ∑ k ∈ Finset.range (deg - i), packRow deg (i + (k + 1)) c * Y_MUL ^ k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']
    nth_rw 1 [Y_MUL_eq_pow18]
    have hexp : X_MUL ^ j * (X_MUL * X_MUL ^ (17 - j)) = X_MUL ^ 18 := by
      rw [← pow_succ', ← pow_add]
      exact congrArg (X_MUL ^ ·) (by omega)
    generalize X_MUL = X at hexp ⊢
    generalize Y_MUL = Y
    rw [← hexp]; ring
  rw [hhi, add_comm, Nat.add_mul_div_left _ _ (pow_pos X_MUL_pos j), Nat.add_mul_mod_self_left]
  exact digit_sum_get X_MUL X_MUL_pos (deg + 1 - i) (c i) (hcell i (by omega)) j (by omega)

def HasRep (deg S p : Nat) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ c : Nat → Nat → Nat, triSum deg c ≤ S ∧ p = packPoly deg c ∧
    ∀ l0 l1 l2 : ℝ, f l0 l1 l2 = evalCoeff deg c l0 l1 l2

private lemma HasRep.zero (deg : Nat) : HasRep deg 0 0 (fun _ _ _ => 0) :=
  ⟨fun _ _ => 0, by simp [triSum], by simp [packPoly, packRow], fun _ _ _ => by simp [evalCoeff]⟩

private lemma HasRep.mono {deg S1 S2 p : Nat} {f : ℝ → ℝ → ℝ → ℝ}
    (h : HasRep deg S1 p f) (hle : S1 ≤ S2) : HasRep deg S2 p f := by
  rcases h with ⟨c, hs, hp, hf⟩; exact ⟨c, le_trans hs hle, hp, hf⟩

private lemma HasRep.add {deg S1 S2 p1 p2 : Nat} {f1 f2 : ℝ → ℝ → ℝ → ℝ}
    (h1 : HasRep deg S1 p1 f1) (h2 : HasRep deg S2 p2 f2) :
    HasRep deg (S1 + S2) (p1 + p2) (fun l0 l1 l2 => f1 l0 l1 l2 + f2 l0 l1 l2) := by
  rcases h1 with ⟨c1, hs1, rfl, hf1⟩
  rcases h2 with ⟨c2, hs2, rfl, hf2⟩
  refine ⟨fun i j => c1 i j + c2 i j, ?_, ?_, fun l0 l1 l2 => ?_⟩
  · unfold triSum at hs1 hs2 ⊢
    simp_rw [Finset.sum_add_distrib]; omega
  · unfold packPoly packRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.add_mul, ← Finset.sum_add_distrib]
    exact congrArg (· * Y_MUL ^ i)
      (Finset.sum_congr rfl fun j _ => (Nat.add_mul _ _ _).symm)
  · dsimp only; rw [hf1, hf2]; unfold evalCoeff
    simp_rw [Nat.cast_add, add_mul, Finset.sum_add_distrib]

private lemma HasRep.scaleN {deg S p : Nat} {f : ℝ → ℝ → ℝ → ℝ} (a : Nat)
    (h : HasRep deg S p f) :
    HasRep deg (a * S) (a * p) (fun l0 l1 l2 => (a : ℝ) * f l0 l1 l2) := by
  rcases h with ⟨c, hs, rfl, hf⟩
  refine ⟨fun i j => a * c i j, ?_, ?_, fun l0 l1 l2 => ?_⟩
  · unfold triSum at hs ⊢
    have : (∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1 - i), a * c i j) =
        a * ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1 - i), c i j := by
      simp_rw [← Finset.mul_sum]
    rw [this]; exact Nat.mul_le_mul_left a hs
  · unfold packPoly packRow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    exact congrArg (· * Y_MUL ^ i)
      (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)
  · dsimp only; rw [hf]; unfold evalCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma HasRep.mul_one_lin {deg S p : Nat} {f : ℝ → ℝ → ℝ → ℝ}
    (c0 c1 c2 : Nat) (h : HasRep deg S p f) :
    HasRep (deg + 1) ((c0 + c1 + c2) * S)
      (p * (c0 + (c1 * Y_MUL + c2 * X_MUL)))
      (fun l0 l1 l2 => ((c0 : ℝ) * l0 + (c1 : ℝ) * l1 + (c2 : ℝ) * l2) * f l0 l1 l2) := by
  rcases h with ⟨c, hs, rfl, hf⟩
  let d : Nat → Nat → Nat := fun i j =>
    (if i + j ≤ deg then c0 * c i j else 0) +
    (if 1 ≤ i then c1 * c (i - 1) j else 0) +
    (if 1 ≤ j then c2 * c i (j - 1) else 0)
  have hsum_d : triSum (deg + 1) d = (c0 + c1 + c2) * triSum deg c := by
    have hpart0 : ∑ i ∈ Finset.range (deg + 2), ∑ j ∈ Finset.range (deg + 2 - i),
        (if i + j ≤ deg then c0 * c i j else 0) = c0 * triSum deg c := by
      unfold triSum
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : ∑ j ∈ Finset.range (deg + 2 - (deg + 1)),
          (if (deg + 1) + j ≤ deg then c0 * c (deg + 1) j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show ¬(deg + 1 + j ≤ deg) by omega]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show deg + 2 - i = (deg + 1 - i) + 1 by omega, Finset.sum_range_succ]
      simp only [show ¬(i + (deg + 1 - i) ≤ deg) by omega, ↓reduceIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ deg - i := by have := Finset.mem_range.mp hj; omega
      simp [show i + j ≤ deg by omega]
    have hpart1 : ∑ i ∈ Finset.range (deg + 2), ∑ j ∈ Finset.range (deg + 2 - i),
        (if 1 ≤ i then c1 * c (i - 1) j else 0) = c1 * triSum deg c := by
      unfold triSum
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ (0 : Nat)) by omega, ↓reduceIte, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, show deg + 2 - (i + 1) = deg + 1 - i by omega]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hpart2 : ∑ i ∈ Finset.range (deg + 2), ∑ j ∈ Finset.range (deg + 2 - i),
        (if 1 ≤ j then c2 * c i (j - 1) else 0) = c2 * triSum deg c := by
      unfold triSum
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : ∑ j ∈ Finset.range (deg + 2 - (deg + 1)),
          (if 1 ≤ j then c2 * c (deg + 1) (j - 1) else 0) = 0 := by
        simp [show deg + 2 - (deg + 1) = 1 by omega]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show deg + 2 - i = (deg + 1 - i) + 1 by omega, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ (0 : Nat)) by omega, ↓reduceIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    unfold triSum at hpart0 hpart1 hpart2 ⊢
    simp_rw [d, Finset.sum_add_distrib]
    rw [hpart0, hpart1, hpart2]; ring
  have hpack_d : packPoly deg c * (c0 + (c1 * Y_MUL + c2 * X_MUL)) = packPoly (deg + 1) d := by
    have h0 : packPoly deg c * c0 = ∑ i ∈ Finset.range (deg + 2),
        (∑ j ∈ Finset.range (deg + 2 - i), (if i + j ≤ deg then c0 * c i j else 0) * X_MUL ^ j) * Y_MUL ^ i := by
      rw [Finset.sum_range_succ]
      have hlast : (∑ j ∈ Finset.range (deg + 2 - (deg + 1)),
          (if deg + 1 + j ≤ deg then c0 * c (deg + 1) j else 0) * X_MUL ^ j) * Y_MUL ^ (deg + 1) = 0 := by
        simp [show deg + 2 - (deg + 1) = 1 by omega]
      rw [hlast, add_zero]; unfold packPoly packRow; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show deg + 2 - i = (deg + 1 - i) + 1 by omega, Finset.sum_range_succ]
      simp only [show ¬(i + (deg + 1 - i) ≤ deg) by omega, ↓reduceIte, zero_mul, add_zero]
      rw [show (∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j) * Y_MUL ^ i * c0 =
            ((∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j) * c0) * Y_MUL ^ i by
              rw [mul_assoc, mul_comm (Y_MUL ^ i) c0, ← mul_assoc]]
      refine congrArg (· * Y_MUL ^ i) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ deg - i := by have := Finset.mem_range.mp hj; omega
      simp only [show i + j ≤ deg by omega, ↓reduceIte]
      rw [mul_assoc, mul_comm (X_MUL ^ j) c0, ← mul_assoc, mul_comm (c i j) c0]
    have h1 : packPoly deg c * (c1 * Y_MUL) = ∑ i ∈ Finset.range (deg + 2),
        (∑ j ∈ Finset.range (deg + 2 - i), (if 1 ≤ i then c1 * c (i - 1) j else 0) * X_MUL ^ j) * Y_MUL ^ i := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ (0 : Nat)) by omega, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      unfold packPoly packRow; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show deg + 2 - (i + 1) = deg + 1 - i by omega, pow_succ]
      simp only [show 1 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [show (∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j) * Y_MUL ^ i * (c1 * Y_MUL) =
            ((∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j) * c1) * (Y_MUL ^ i * Y_MUL) by
              generalize Y_MUL = Y; ring]
      refine congrArg (· * (Y_MUL ^ i * Y_MUL)) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by
        rw [mul_assoc, mul_comm (X_MUL ^ j) c1, ← mul_assoc, mul_comm (c i j) c1]
    have h2 : packPoly deg c * (c2 * X_MUL) = ∑ i ∈ Finset.range (deg + 2),
        (∑ j ∈ Finset.range (deg + 2 - i), (if 1 ≤ j then c2 * c i (j - 1) else 0) * X_MUL ^ j) * Y_MUL ^ i := by
      rw [Finset.sum_range_succ]
      have hlast : (∑ j ∈ Finset.range (deg + 2 - (deg + 1)),
          (if 1 ≤ j then c2 * c (deg + 1) (j - 1) else 0) * X_MUL ^ j) * Y_MUL ^ (deg + 1) = 0 := by
        simp [show deg + 2 - (deg + 1) = 1 by omega]
      rw [hlast, add_zero]; unfold packPoly packRow; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show deg + 2 - i = (deg + 1 - i) + 1 by omega, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ (0 : Nat)) by omega, ↓reduceIte, zero_mul, add_zero]
      rw [show (∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j) * Y_MUL ^ i * (c2 * X_MUL) =
            ((∑ j ∈ Finset.range (deg + 1 - i), c i j * X_MUL ^ j) * (c2 * X_MUL)) * Y_MUL ^ i by
              rw [mul_assoc, mul_comm (Y_MUL ^ i) (c2 * X_MUL), ← mul_assoc]]
      refine congrArg (· * Y_MUL ^ i) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      generalize X_MUL = X; ring
    rw [mul_add, mul_add, h0, h1, h2]
    unfold packPoly packRow
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    refine congrArg (· * Y_MUL ^ i) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [d, Nat.add_mul, Nat.add_assoc]
  have heval_d : ∀ l0 l1 l2 : ℝ,
      ((c0 : ℝ) * l0 + (c1 : ℝ) * l1 + (c2 : ℝ) * l2) * evalCoeff deg c l0 l1 l2 =
        evalCoeff (deg + 1) d l0 l1 l2 := by
    intro l0 l1 l2
    have h0 : (c0 : ℝ) * l0 * evalCoeff deg c l0 l1 l2 =
        ∑ i ∈ Finset.range (deg + 2), ∑ j ∈ Finset.range (deg + 2 - i),
          ((if i + j ≤ deg then c0 * c i j else 0 : Nat) : ℝ) * l0 ^ (deg + 1 - i - j) * l1 ^ i * l2 ^ j := by
      rw [Finset.sum_range_succ]
      have hlast : ∑ j ∈ Finset.range (deg + 2 - (deg + 1)),
          ((if deg + 1 + j ≤ deg then c0 * c (deg + 1) j else 0 : Nat) : ℝ) *
            l0 ^ (deg + 1 - (deg + 1) - j) * l1 ^ (deg + 1) * l2 ^ j = 0 := by
        simp [show deg + 2 - (deg + 1) = 1 by omega]
      rw [hlast, add_zero]; unfold evalCoeff; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show deg + 2 - i = (deg + 1 - i) + 1 by omega, Finset.sum_range_succ]
      simp only [show ¬(i + (deg + 1 - i) ≤ deg) by omega, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ deg - i := by have := Finset.mem_range.mp hj; omega
      simp only [show i + j ≤ deg by omega, ↓reduceIte, Nat.cast_mul]
      rw [show deg + 1 - i - j = (deg - i - j) + 1 by omega, pow_succ]; ring
    have h1 : (c1 : ℝ) * l1 * evalCoeff deg c l0 l1 l2 =
        ∑ i ∈ Finset.range (deg + 2), ∑ j ∈ Finset.range (deg + 2 - i),
          ((if 1 ≤ i then c1 * c (i - 1) j else 0 : Nat) : ℝ) * l0 ^ (deg + 1 - i - j) * l1 ^ i * l2 ^ j := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ (0 : Nat)) by omega, ↓reduceIte, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      unfold evalCoeff; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show deg + 2 - (i + 1) = deg + 1 - i by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_mul]
      rw [show deg + 1 - (i + 1) - j = deg - i - j by omega, pow_succ]; ring
    have h2 : (c2 : ℝ) * l2 * evalCoeff deg c l0 l1 l2 =
        ∑ i ∈ Finset.range (deg + 2), ∑ j ∈ Finset.range (deg + 2 - i),
          ((if 1 ≤ j then c2 * c i (j - 1) else 0 : Nat) : ℝ) * l0 ^ (deg + 1 - i - j) * l1 ^ i * l2 ^ j := by
      rw [Finset.sum_range_succ]
      have hlast : ∑ j ∈ Finset.range (deg + 2 - (deg + 1)),
          ((if 1 ≤ j then c2 * c (deg + 1) (j - 1) else 0 : Nat) : ℝ) *
            l0 ^ (deg + 1 - (deg + 1) - j) * l1 ^ (deg + 1) * l2 ^ j = 0 := by
        simp [show deg + 2 - (deg + 1) = 1 by omega]
      rw [hlast, add_zero]; unfold evalCoeff; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show deg + 2 - i = (deg + 1 - i) + 1 by omega, Finset.sum_range_succ']
      simp only [show ¬(1 ≤ (0 : Nat)) by omega, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_mul]
      rw [show deg + 1 - i - (j + 1) = deg - i - j by omega, pow_succ]; ring
    rw [add_mul, add_mul, h0, h1, h2]
    unfold evalCoeff
    simp_rw [d, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  refine ⟨d, by rw [hsum_d]; exact Nat.mul_le_mul_left _ hs, hpack_d, fun l0 l1 l2 => by dsimp only; rw [hf]; exact heval_d l0 l1 l2⟩

private lemma HasRep.one (c0 : Nat) : HasRep 0 c0 c0 (fun _ _ _ => (c0 : ℝ)) := by
  refine ⟨fun _ _ => c0, by simp [triSum], by simp [packPoly, packRow], fun _ _ _ => by simp [evalCoeff]⟩

private lemma HasRep.pow_lin (c0 c1 c2 : Nat) :
    ∀ k : Nat, HasRep k ((c0 + c1 + c2) ^ k)
      ((c0 + (c1 * Y_MUL + c2 * X_MUL)) ^ k)
      (fun l0 l1 l2 => ((c0 : ℝ) * l0 + (c1 : ℝ) * l1 + (c2 : ℝ) * l2) ^ k)
  | 0 => by simpa [pow_zero] using HasRep.one 1
  | k + 1 => by
    have ih := HasRep.pow_lin c0 c1 c2 k
    have h := ih.mul_one_lin c0 c1 c2
    have heqS : (c0 + c1 + c2) * (c0 + c1 + c2) ^ k = (c0 + c1 + c2) ^ (k + 1) := by ring
    have heqP : (c0 + (c1 * Y_MUL + c2 * X_MUL)) ^ k * (c0 + (c1 * Y_MUL + c2 * X_MUL)) =
        (c0 + (c1 * Y_MUL + c2 * X_MUL)) ^ (k + 1) := by ring
    rcases h with ⟨d, hs, hp, hf⟩
    exact ⟨d, by rwa [← heqS], by rwa [← heqP], fun l0 l1 l2 => by dsimp only; rw [pow_succ', ← hf l0 l1 l2]⟩

private lemma HasRep.mul {d1 d2 S1 S2 p1 p2 : Nat} {f1 f2 : ℝ → ℝ → ℝ → ℝ}
    (h1 : HasRep d1 S1 p1 f1) (h2 : HasRep d2 S2 p2 f2) :
    HasRep (d1 + d2) (S1 * S2) (p1 * p2) (fun l0 l1 l2 => f1 l0 l1 l2 * f2 l0 l1 l2) := by
  rcases h1 with ⟨c1, hs1, rfl, hf1⟩
  rcases h2 with ⟨c2, hs2, rfl, hf2⟩
  let c : Nat → Nat → Nat := fun i j =>
    ∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1),
      if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
        c1 i1 j1 * c2 (i - i1) (j - j1)
      else 0
  have hsum : triSum (d1 + d2) c = triSum d1 c1 * triSum d2 c2 := by
    unfold triSum
    rw [Finset.sum_mul]
    have hswap : ∀ i j, c i j = ∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1),
        if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
          c1 i1 j1 * c2 (i - i1) (j - j1)
        else 0 := fun _ _ => rfl
    simp_rw [hswap]
    have h1 : ∀ (F : Nat → Nat → Nat → Nat → Nat),
        ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i),
          ∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1), F i j i1 j1 =
        ∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1),
          ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i), F i j i1 j1 := by
      intro F
      calc _ = ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ i1 ∈ Finset.range (d1 + 1),
                ∑ j ∈ Finset.range (d1 + d2 + 1 - i), ∑ j1 ∈ Finset.range (d1 + 1 - i1), F i j i1 j1 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i1 ∈ Finset.range (d1 + 1), ∑ i ∈ Finset.range (d1 + d2 + 1),
                ∑ j ∈ Finset.range (d1 + d2 + 1 - i), ∑ j1 ∈ Finset.range (d1 + 1 - i1), F i j i1 j1 :=
              Finset.sum_comm
        _ = ∑ i1 ∈ Finset.range (d1 + 1), ∑ i ∈ Finset.range (d1 + d2 + 1),
                ∑ j1 ∈ Finset.range (d1 + 1 - i1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i), F i j i1 j1 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i1 hi1 => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hi1' : i1 ≤ d1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
    have hj1' : j1 ≤ d1 - i1 := by have := Finset.mem_range.mp hj1; omega
    rw [Finset.mul_sum]
    symm
    have hbij_i : ∑ i2 ∈ Finset.range (d2 + 1), c1 i1 j1 * ∑ j2 ∈ Finset.range (d2 + 1 - i2), c2 i2 j2 =
        ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i),
          if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
            c1 i1 j1 * c2 (i - i1) (j - j1)
          else 0 := by
      have hinner : ∀ i ∈ Finset.range (d1 + d2 + 1),
          (∑ j ∈ Finset.range (d1 + d2 + 1 - i),
            if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
              c1 i1 j1 * c2 (i - i1) (j - j1)
            else 0) =
          if i1 ≤ i ∧ i - i1 ≤ d2 then
            c1 i1 j1 * ∑ j2 ∈ Finset.range (d2 + 1 - (i - i1)), c2 (i - i1) j2
          else 0 := by
        intro i _
        by_cases hci : i1 ≤ i ∧ i - i1 ≤ d2
        · simp only [hci, true_and, ↓reduceIte, Finset.mul_sum]
          have hsub : ∀ j ∈ Finset.range (d1 + d2 + 1 - i),
              (if j1 ≤ j ∧ j - j1 ≤ d2 - (i - i1) then c1 i1 j1 * c2 (i - i1) (j - j1) else 0) =
              (if j ∈ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) then
                c1 i1 j1 * c2 (i - i1) (j - j1) else 0) := by
            intro j _
            by_cases hcj : j1 ≤ j ∧ j - j1 ≤ d2 - (i - i1)
            · have hm : j ∈ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) :=
                Finset.mem_image.mpr ⟨j - j1, Finset.mem_range.mpr (by omega), by omega⟩
              exact (ite_eq_left hcj).trans (ite_eq_left hm).symm
            · have hnm : j ∉ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) := by
                intro hm; rcases Finset.mem_image.mp hm with ⟨j2, hj2, heq⟩
                have := Finset.mem_range.mp hj2; omega
              simp only [hcj, hnm, ↓reduceIte]
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
          have hfilt : (Finset.range (d1 + d2 + 1 - i)).filter
              (· ∈ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·)) =
              (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) := by
            ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hm; rcases Finset.mem_image.mp hm with ⟨j2, hj2, rfl⟩
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj2; omega)
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => by omega)]
          refine Finset.sum_congr rfl fun j2 _ => by rw [Nat.add_sub_cancel_left]
        · simp only [hci, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [show ¬(i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1)) by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner]
      have hsub_i : ∀ i ∈ Finset.range (d1 + d2 + 1),
          (if i1 ≤ i ∧ i - i1 ≤ d2 then
            c1 i1 j1 * ∑ j2 ∈ Finset.range (d2 + 1 - (i - i1)), c2 (i - i1) j2 else 0) =
          (if i ∈ (Finset.range (d2 + 1)).image (i1 + ·) then
            c1 i1 j1 * ∑ j2 ∈ Finset.range (d2 + 1 - (i - i1)), c2 (i - i1) j2 else 0) := by
        intro i _
        by_cases hci : i1 ≤ i ∧ i - i1 ≤ d2
        · have hm : i ∈ (Finset.range (d2 + 1)).image (i1 + ·) :=
            Finset.mem_image.mpr ⟨i - i1, Finset.mem_range.mpr (by omega), by omega⟩
          exact (ite_eq_left hci).trans (ite_eq_left hm).symm
        · have hnm : i ∉ (Finset.range (d2 + 1)).image (i1 + ·) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨i2, hi2, heq⟩
            have := Finset.mem_range.mp hi2; omega
          simp only [hci, hnm, ↓reduceIte]
      rw [Finset.sum_congr rfl hsub_i, ← Finset.sum_filter]
      have hfilt_i : (Finset.range (d1 + d2 + 1)).filter
          (· ∈ (Finset.range (d2 + 1)).image (i1 + ·)) =
          (Finset.range (d2 + 1)).image (i1 + ·) := by
        ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hm; rcases Finset.mem_image.mp hm with ⟨i2, hi2, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi2; omega)
      rw [hfilt_i, Finset.sum_image (fun _ _ _ _ h => by omega)]
      refine Finset.sum_congr rfl fun i2 _ => by rw [Nat.add_sub_cancel_left]
    exact hbij_i
  have hpack_eval : ∀ (m : Type) [CommSemiring m] (vz vx vy : m),
      (∑ i ∈ Finset.range (d1 + d2 + 1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i),
        (c i j : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j) =
      (∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1),
        (c1 i1 j1 : m) * vz ^ (d1 - i1 - j1) * vx ^ i1 * vy ^ j1) *
      (∑ i2 ∈ Finset.range (d2 + 1), ∑ j2 ∈ Finset.range (d2 + 1 - i2),
        (c2 i2 j2 : m) * vz ^ (d2 - i2 - j2) * vx ^ i2 * vy ^ j2) := by
    intro m _ vz vx vy
    rw [Finset.sum_mul]
    have h1 :
        ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i),
          (c i j : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j =
        ∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1),
          ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i),
            (if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
              (c1 i1 j1 : m) * (c2 (i - i1) (j - j1) : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j
            else 0) := by
      have hterm : ∀ i j,
          (c i j : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j =
          ∑ i1 ∈ Finset.range (d1 + 1), ∑ j1 ∈ Finset.range (d1 + 1 - i1),
            if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
              (c1 i1 j1 : m) * (c2 (i - i1) (j - j1) : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j
            else 0 := by
        intro i j; dsimp only [c]; push_cast
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i1 _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => by split_ifs <;> simp
      simp_rw [hterm]
      calc _ = ∑ i ∈ Finset.range (d1 + d2 + 1), ∑ i1 ∈ Finset.range (d1 + 1),
                ∑ j ∈ Finset.range (d1 + d2 + 1 - i), ∑ j1 ∈ Finset.range (d1 + 1 - i1), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i1 ∈ Finset.range (d1 + 1), ∑ i ∈ Finset.range (d1 + d2 + 1),
                ∑ j ∈ Finset.range (d1 + d2 + 1 - i), ∑ j1 ∈ Finset.range (d1 + 1 - i1), _ :=
              Finset.sum_comm
        _ = ∑ i1 ∈ Finset.range (d1 + 1), ∑ i ∈ Finset.range (d1 + d2 + 1),
                ∑ j1 ∈ Finset.range (d1 + 1 - i1), ∑ j ∈ Finset.range (d1 + d2 + 1 - i), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i1 hi1 => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hi1' : i1 ≤ d1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
    have hj1' : j1 ≤ d1 - i1 := by have := Finset.mem_range.mp hj1; omega
    have hinner : ∀ i ∈ Finset.range (d1 + d2 + 1),
        (∑ j ∈ Finset.range (d1 + d2 + 1 - i),
          if i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1) then
            (c1 i1 j1 : m) * (c2 (i - i1) (j - j1) : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j
          else 0) =
        if i1 ≤ i ∧ i - i1 ≤ d2 then
          ((c1 i1 j1 : m) * vz ^ (d1 - i1 - j1) * vx ^ i1 * vy ^ j1) *
            ∑ j2 ∈ Finset.range (d2 + 1 - (i - i1)), (c2 (i - i1) j2 : m) * vz ^ (d2 - (i - i1) - j2) * vx ^ (i - i1) * vy ^ j2
        else 0 := by
      intro i _
      by_cases hci : i1 ≤ i ∧ i - i1 ≤ d2
      · simp only [hci, true_and, ↓reduceIte, Finset.mul_sum]
        have hsub : ∀ j ∈ Finset.range (d1 + d2 + 1 - i),
            (if j1 ≤ j ∧ j - j1 ≤ d2 - (i - i1) then
              (c1 i1 j1 : m) * (c2 (i - i1) (j - j1) : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j else 0) =
            (if j ∈ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) then
              (c1 i1 j1 : m) * (c2 (i - i1) (j - j1) : m) * vz ^ (d1 + d2 - i - j) * vx ^ i * vy ^ j else 0) := by
          intro j _
          by_cases hcj : j1 ≤ j ∧ j - j1 ≤ d2 - (i - i1)
          · have hm : j ∈ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) :=
              Finset.mem_image.mpr ⟨j - j1, Finset.mem_range.mpr (by omega), by omega⟩
            exact (ite_eq_left hcj).trans (ite_eq_left hm).symm
          · have hnm : j ∉ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨j2, hj2, heq⟩
              have := Finset.mem_range.mp hj2; omega
            simp only [hcj, hnm, ↓reduceIte]
        rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
        have hfilt : (Finset.range (d1 + d2 + 1 - i)).filter (· ∈ (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·)) =
            (Finset.range (d2 + 1 - (i - i1))).image (j1 + ·) := by
          ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hm; rcases Finset.mem_image.mp hm with ⟨j2, hj2, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj2; omega)
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_congr rfl fun j2 hj2 => ?_
        have hj2' : j2 ≤ d2 - (i - i1) := by have := Finset.mem_range.mp hj2; omega
        rw [Nat.add_sub_cancel_left,
            show d1 + d2 - i - (j1 + j2) = (d1 - i1 - j1) + (d2 - (i - i1) - j2) by omega,
            show vx ^ i = vx ^ i1 * vx ^ (i - i1) by rw [← pow_add, show i1 + (i - i1) = i by omega],
            pow_add, pow_add]; ring
      · simp only [hci, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [show ¬(i1 ≤ i ∧ j1 ≤ j ∧ i - i1 ≤ d2 ∧ j - j1 ≤ d2 - (i - i1)) by omega, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    have hsub_i : ∀ i ∈ Finset.range (d1 + d2 + 1),
        (if i1 ≤ i ∧ i - i1 ≤ d2 then
          ((c1 i1 j1 : m) * vz ^ (d1 - i1 - j1) * vx ^ i1 * vy ^ j1) *
            ∑ j2 ∈ Finset.range (d2 + 1 - (i - i1)), (c2 (i - i1) j2 : m) * vz ^ (d2 - (i - i1) - j2) * vx ^ (i - i1) * vy ^ j2
        else 0) =
        (if i ∈ (Finset.range (d2 + 1)).image (i1 + ·) then
          ((c1 i1 j1 : m) * vz ^ (d1 - i1 - j1) * vx ^ i1 * vy ^ j1) *
            ∑ j2 ∈ Finset.range (d2 + 1 - (i - i1)), (c2 (i - i1) j2 : m) * vz ^ (d2 - (i - i1) - j2) * vx ^ (i - i1) * vy ^ j2
        else 0) := by
      intro i _
      by_cases hci : i1 ≤ i ∧ i - i1 ≤ d2
      · have hm : i ∈ (Finset.range (d2 + 1)).image (i1 + ·) :=
          Finset.mem_image.mpr ⟨i - i1, Finset.mem_range.mpr (by omega), by omega⟩
        exact (ite_eq_left hci).trans (ite_eq_left hm).symm
      · have hnm : i ∉ (Finset.range (d2 + 1)).image (i1 + ·) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨i2, hi2, heq⟩
          have := Finset.mem_range.mp hi2; omega
        simp only [hci, hnm, ↓reduceIte]
    rw [Finset.sum_congr rfl hsub_i, ← Finset.sum_filter]
    have hfilt_i : (Finset.range (d1 + d2 + 1)).filter (· ∈ (Finset.range (d2 + 1)).image (i1 + ·)) =
        (Finset.range (d2 + 1)).image (i1 + ·) := by
      ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hm; rcases Finset.mem_image.mp hm with ⟨i2, hi2, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi2; omega)
    rw [hfilt_i, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i2 _ => by rw [Nat.add_sub_cancel_left]
  refine ⟨c, by rw [hsum]; exact Nat.mul_le_mul hs1 hs2, ?_, fun l0 l1 l2 => ?_⟩
  · have hp := hpack_eval Nat 1 Y_MUL X_MUL
    have hrw : ∀ (dd : Nat) (cc : Nat → Nat → Nat),
        packPoly dd cc = ∑ i ∈ Finset.range (dd + 1), ∑ j ∈ Finset.range (dd + 1 - i),
          (cc i j : Nat) * 1 ^ (dd - i - j) * Y_MUL ^ i * X_MUL ^ j := by
      intro dd cc; unfold packPoly packRow
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [one_pow, mul_one]
      rw [mul_assoc, mul_comm (X_MUL ^ j) (Y_MUL ^ i), ← mul_assoc]
    rw [hrw, hrw, hrw]; exact hp.symm
  · dsimp only; rw [hf1, hf2]; exact (hpack_eval ℝ l0 l1 l2).symm


def powList (a : Nat) (n : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, cur => [cur]
    | k + 1, cur => cur :: go k (Nat.mul cur a)
  go n 1

def evalDegOne (wantPos : Bool) (c1d : List (Nat × Nat × SNat)) (sp rp qup : List Nat) : Nat :=
  let rec go : List (Nat × Nat × SNat) → Nat → Nat
    | [], acc => acc
    | (b, k, c) :: rest, acc =>
      match wantPos, c with
      | true, .p a =>
        go rest (Nat.add acc (Nat.mul a (Nat.mul (sp.getD b 0) (Nat.mul (rp.getD k 0) (qup.getD (Nat.sub 17 (Nat.add b k)) 0)))))
      | false, .m a =>
        go rest (Nat.add acc (Nat.mul a (Nat.mul (sp.getD b 0) (Nat.mul (rp.getD k 0) (qup.getD (Nat.sub 17 (Nat.add b k)) 0)))))
      | _, _ => go rest acc
  go c1d 0

def evalDegBnd (c1d : List (Nat × Nat × SNat)) (sSum rSum q3 : Nat) : Nat :=
  let rec go : List (Nat × Nat × SNat) → Nat → Nat
    | [], acc => acc
    | (b, k, c) :: rest, acc =>
      go rest (Nat.add acc (Nat.mul (snatAbs c)
        (Nat.mul (Nat.pow sSum b) (Nat.mul (Nat.pow rSum k) (Nat.pow q3 (Nat.sub 17 (Nat.add b k)))))))
  go c1d 0

def evalDegList (wantPos : Bool) (sp rp qup : List Nat) : List (List (Nat × Nat × SNat)) → List Nat
  | [] => []
  | es :: rest => evalDegOne wantPos es sp rp qup :: evalDegList wantPos sp rp qup rest

def evalDegBndList (sSum rSum q3 : Nat) : List (List (Nat × Nat × SNat)) → List Nat
  | [] => []
  | es :: rest => evalDegBnd es sSum rSum q3 :: evalDegBndList sSum rSum q3 rest

def dotW (eds : List Nat) (j a_v b_v qv : Nat) : Nat :=
  let rec go : Nat → List Nat → Nat → Nat
    | _, [], acc => acc
    | d, e :: rest, acc =>
      let w := vWeight d j a_v b_v qv
      if Nat.beq w 0 then go (Nat.add d 1) rest acc
      else go (Nat.add d 1) rest (Nat.add acc (Nat.mul w e))
  go 0 eds 0

def allNegRow (len : Nat) (pr pn : Nat) : Bool :=
  match len with
  | 0 => true
  | k + 1 =>
    Nat.blt (Nat.mod pr X_MUL) (Nat.mod pn X_MUL) &&
    allNegRow k (Nat.div pr X_MUL) (Nat.div pn X_MUL)

def allNegTri (pr pn : Nat) : Bool :=
  let rec go : Nat → Nat → Nat → Nat → Bool
    | 0, _, _, _ => true
    | k + 1, len, a, b =>
      allNegRow len a b &&
      go k (Nat.sub len 1) (Nat.div a Y_MUL) (Nat.div b Y_MUL)
  go 18 18 pr pn

def checkLeafEd (a_v b_v qv Q s0 s1 s2 r0 r1 r2 : Nat) : Bool :=
  let LencS := Nat.add s0 (Nat.add (Nat.mul s1 Y_MUL) (Nat.mul s2 X_MUL))
  let LencR := Nat.add r0 (Nat.add (Nat.mul r1 Y_MUL) (Nat.mul r2 X_MUL))
  let QU := Nat.mul Q U_BASE
  let sp := powList LencS 17
  let rp := powList LencR 17
  let qup := powList QU 17
  let ep := evalDegList true sp rp qup c1ByDeg
  let en := evalDegList false sp rp qup c1ByDeg
  let eb := evalDegBndList (Nat.add s0 (Nat.add s1 s2)) (Nat.add r0 (Nat.add r1 r2)) (Nat.mul 3 Q) c1ByDeg
  (List.range 18).all fun j =>
    Nat.blt (dotW eb j a_v b_v qv) X_MUL &&
    allNegTri (dotW ep j a_v b_v qv) (dotW en j a_v b_v qv)


private lemma powList_getD (a : Nat) : ∀ (n m : Nat), m ≤ n →
    (powList a n).getD m 0 = a ^ m := by
  have hgo : ∀ (k cur m : Nat), m ≤ k → (powList.go a k cur).getD m 0 = cur * a ^ m := by
    intro k
    induction k with
    | zero => intro cur m hm; obtain rfl := Nat.le_zero.mp hm; simp [powList.go]
    | succ k' ih =>
      intro cur m hm
      cases m with
      | zero => simp [powList.go]
      | succ m' =>
        simp only [powList.go, List.getD_cons_succ]
        rw [ih (Nat.mul cur a) m' (by omega), Nat.mul_eq, pow_succ']; ring
  intro n m hm; unfold powList; rw [hgo n 1 m hm, one_mul]

private lemma allNegRow_sound (len pr pn : Nat) (h : allNegRow len pr pn = true) :
    ∀ j < len, (pr / X_MUL ^ j) % X_MUL < (pn / X_MUL ^ j) % X_MUL := by
  induction len generalizing pr pn with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [allNegRow, Bool.and_eq_true, Nat.blt_eq] at h
    intro j hj
    cases j with
    | zero => simpa only [pow_zero, Nat.div_one, nat_mod_eq_hmod] using h.1
    | succ j' =>
      have := ih (Nat.div pr X_MUL) (Nat.div pn X_MUL) h.2 j' (by omega)
      simpa only [pow_succ', ← Nat.div_div_eq_div_mul, nat_div_eq_hdiv] using this

private lemma allNegTri_sound (pr pn : Nat) (h : allNegTri pr pn = true) :
    ∀ i < 18, ∀ j < 18 - i, lane pr i j < lane pn i j := by
  have hgo : ∀ (k i0 a b : Nat), i0 + k = 18 →
      allNegTri.go k (18 - i0) a b = true →
      ∀ r < k, ∀ j < 18 - (i0 + r),
        ((a / Y_MUL ^ r) / X_MUL ^ j) % X_MUL < ((b / Y_MUL ^ r) / X_MUL ^ j) % X_MUL := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ r hr; omega
    | succ k' ih =>
      intro i0 a b hsum hok r hr j hj
      simp only [allNegTri.go, Bool.and_eq_true] at hok
      cases r with
      | zero =>
        simpa using allNegRow_sound (18 - i0) a b hok.1 j (by omega)
      | succ r' =>
        have hok2 : allNegTri.go k' (18 - (i0 + 1)) (Nat.div a Y_MUL) (Nat.div b Y_MUL) = true := by
          have : Nat.sub (18 - i0) 1 = 18 - (i0 + 1) := by simp [Nat.sub_eq]; omega
          rw [← this]; exact hok.2
        have := ih (i0 + 1) (Nat.div a Y_MUL) (Nat.div b Y_MUL) (by omega) hok2 r' (by omega) j (by omega)
        simpa only [pow_succ', ← Nat.div_div_eq_div_mul, nat_div_eq_hdiv] using this
  intro i hi j hj
  exact hgo 18 0 pr pn (by omega) h i hi j (by omega)

private lemma hasRep_snat_pair (Q s0 s1 s2 r0 r1 r2 : Nat)
    (c1d : List (Nat × Nat × SNat)) (hbd : ∀ e ∈ c1d, e.1 + e.2.1 ≤ 17)
    (l0 l1 l2 : ℝ) (hlsum : l0 + l1 + l2 = 1) :
    let LencS := s0 + (s1 * Y_MUL + s2 * X_MUL)
    let LencR := r0 + (r1 * Y_MUL + r2 * X_MUL)
    let QU := Q * U_BASE
    let sSum := s0 + (s1 + s2)
    let rSum := r0 + (r1 + r2)
    let q3 := 3 * Q
    let sp := powList LencS 17
    let rp := powList LencR 17
    let qup := powList QU 17
    ∃ fp fn : ℝ → ℝ → ℝ → ℝ,
      HasRep 17 (evalDegBnd c1d sSum rSum q3) (evalDegOne true c1d sp rp qup) fp ∧
      HasRep 17 (evalDegBnd c1d sSum rSum q3) (evalDegOne false c1d sp rp qup) fn ∧
      (fp l0 l1 l2 - fn l0 l1 l2 =
        (Q : ℝ) ^ 17 * evalBK c1d
          (((s0 : ℝ) * l0 + (s1 : ℝ) * l1 + (s2 : ℝ) * l2) / (Q : ℝ))
          (((r0 : ℝ) * l0 + (r1 : ℝ) * l1 + (r2 : ℝ) * l2) / (Q : ℝ)) → True) ∧
      ∀ (_hQ : 0 < Q),
        fp l0 l1 l2 - fn l0 l1 l2 =
          (Q : ℝ) ^ 17 * evalBK c1d
            (((s0 : ℝ) * l0 + (s1 : ℝ) * l1 + (s2 : ℝ) * l2) / (Q : ℝ))
            (((r0 : ℝ) * l0 + (r1 : ℝ) * l1 + (r2 : ℝ) * l2) / (Q : ℝ)) := by
  intro LencS LencR QU sSum rSum q3 sp rp qup
  have hQ_u : HasRep 1 q3 QU (fun x0 x1 x2 => (Q : ℝ) * (x0 + x1 + x2)) := by
    have hu : HasRep 1 3 U_BASE (fun x0 x1 x2 => (1 : ℝ) * x0 + (1 : ℝ) * x1 + (1 : ℝ) * x2) := by
      have h1 := HasRep.pow_lin 1 1 1 1
      have hS1 : (1 + 1 + 1 : Nat) ^ 1 = 3 := by decide
      have hP1 : (1 + (1 * Y_MUL + 1 * X_MUL)) ^ 1 = U_BASE := by
        rw [pow_one, one_mul, one_mul, U_BASE, Nat.add_comm Y_MUL X_MUL, Nat.add_assoc]
      rcases h1 with ⟨c, hs, hp, hf⟩
      exact ⟨c, by rwa [← hS1], by rwa [← hP1], fun x0 x1 x2 => by
        dsimp only; rw [← hf x0 x1 x2]; dsimp only; rw [pow_one, Nat.cast_one]⟩
    rcases hu.scaleN Q with ⟨c, hs, hp, hf⟩
    refine ⟨c, by dsimp [q3]; rw [Nat.mul_comm]; exact hs, hp, fun x0 x1 x2 => ?_⟩
    dsimp only; rw [← hf x0 x1 x2]; dsimp only; ring
  have hQU_pow : ∀ m : Nat, HasRep m (q3 ^ m) (QU ^ m) (fun x0 x1 x2 => (Q : ℝ) ^ m * (x0 + x1 + x2) ^ m) := by
    intro m; induction m with
    | zero => simpa using HasRep.one 1
    | succ m' ih =>
      have hm := hQ_u.mul ih
      have hdeg : 1 + m' = m' + 1 := Nat.add_comm 1 m'
      rcases hm with ⟨c, hs, hp, hf⟩
      refine ⟨c, ?_, ?_, fun x0 x1 x2 => ?_⟩
      · rw [pow_succ', ← hdeg]
        exact hs
      · rw [pow_succ', ← hdeg]
        exact hp
      · dsimp only
        rw [← hdeg, ← hf x0 x1 x2]
        dsimp only
        rw [hdeg, pow_succ', pow_succ']; ring
  have hterm_rep : ∀ (b k : Nat), b + k ≤ 17 →
      HasRep 17 (sSum ^ b * (rSum ^ k * q3 ^ (17 - (b + k))))
        (sp.getD b 0 * (rp.getD k 0 * qup.getD (17 - (b + k)) 0))
        (fun x0 x1 x2 =>
          ((s0 : ℝ) * x0 + (s1 : ℝ) * x1 + (s2 : ℝ) * x2) ^ b *
          (((r0 : ℝ) * x0 + (r1 : ℝ) * x1 + (r2 : ℝ) * x2) ^ k *
            ((Q : ℝ) ^ (17 - (b + k)) * (x0 + x1 + x2) ^ (17 - (b + k))))) := by
    intro b k hbk
    have hb1 : sp.getD b 0 = LencS ^ b := powList_getD LencS 17 b (by omega)
    have hk1 : rp.getD k 0 = LencR ^ k := powList_getD LencR 17 k (by omega)
    have hq1 : qup.getD (17 - (b + k)) 0 = QU ^ (17 - (b + k)) := powList_getD QU 17 (17 - (b + k)) (by omega)
    rw [hb1, hk1, hq1]
    have hS := HasRep.pow_lin s0 s1 s2 b
    have hR := HasRep.pow_lin r0 r1 r2 k
    have hP := hQU_pow (17 - (b + k))
    have hPR := hR.mul hP
    have hAll := hS.mul hPR
    rw [show b + (k + (17 - (b + k))) = 17 by omega] at hAll
    rw [Nat.add_assoc s0 s1 s2, Nat.add_assoc r0 r1 r2] at hAll
    exact hAll
  have hgo : ∀ (ts : List (Nat × Nat × SNat)), (∀ e ∈ ts, e.1 + e.2.1 ≤ 17) →
      ∀ (ap an ab : Nat) (fap fan : ℝ → ℝ → ℝ → ℝ),
        HasRep 17 ab ap fap → HasRep 17 ab an fan →
        ∃ fp fn : ℝ → ℝ → ℝ → ℝ,
          HasRep 17 (evalDegBnd.go sSum rSum q3 ts ab) (evalDegOne.go true sp rp qup ts ap) fp ∧
          HasRep 17 (evalDegBnd.go sSum rSum q3 ts ab) (evalDegOne.go false sp rp qup ts an) fn ∧
          ∀ (_hQ : 0 < Q),
            fp l0 l1 l2 - fn l0 l1 l2 = (fap l0 l1 l2 - fan l0 l1 l2) +
              (Q : ℝ) ^ 17 * evalBK ts
                (((s0 : ℝ) * l0 + (s1 : ℝ) * l1 + (s2 : ℝ) * l2) / (Q : ℝ))
                (((r0 : ℝ) * l0 + (r1 : ℝ) * l1 + (r2 : ℝ) * l2) / (Q : ℝ)) := by
    intro ts
    induction ts with
    | nil =>
      intro _ ap an ab fap fan hap han
      exact ⟨fap, fan, hap, han, fun _ => by simp [evalBK]⟩
    | cons e rest ih =>
      intro hts ap an ab fap fan hap han
      rcases e with ⟨b, k, c⟩
      have hbk : b + k ≤ 17 := hts (b, k, c) List.mem_cons_self
      have ht_rest : ∀ x ∈ rest, x.1 + x.2.1 ≤ 17 := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      have htr := hterm_rep b k hbk
      cases c with
      | p a =>
        have hpos := hap.add (htr.scaleN a)
        have hneg := han.mono (Nat.le_add_right ab (a * (sSum ^ b * (rSum ^ k * q3 ^ (17 - (b + k))))))
        rcases ih ht_rest _ an _ _ _ hpos hneg with ⟨fp, fn, hfp, hfn, heq⟩
        refine ⟨fp, fn, ?_, ?_, fun hQ => ?_⟩
        · simpa [evalDegBnd.go, evalDegOne.go, snatAbs, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hfp
        · simpa [evalDegBnd.go, evalDegOne.go, snatAbs, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hfn
        · have hQ_ne : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ).ne'
          rw [heq hQ]
          simp only [evalBK, List.map_cons, List.sum_cons, SNat.toReal, hlsum, one_pow, mul_one,
            div_pow, show (Q : ℝ) ^ 17 = (Q : ℝ) ^ (17 - (b + k)) * (Q : ℝ) ^ b * (Q : ℝ) ^ k by
              rw [← pow_add, ← pow_add]; congr 1; omega]
          field_simp [pow_ne_zero b hQ_ne, pow_ne_zero k hQ_ne]
          ring
      | m a =>
        have hpos := hap.mono (Nat.le_add_right ab (a * (sSum ^ b * (rSum ^ k * q3 ^ (17 - (b + k))))))
        have hneg := han.add (htr.scaleN a)
        rcases ih ht_rest ap _ _ _ _ hpos hneg with ⟨fp, fn, hfp, hfn, heq⟩
        refine ⟨fp, fn, ?_, ?_, fun hQ => ?_⟩
        · simpa [evalDegBnd.go, evalDegOne.go, snatAbs, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hfp
        · simpa [evalDegBnd.go, evalDegOne.go, snatAbs, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hfn
        · have hQ_ne : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ).ne'
          rw [heq hQ]
          simp only [evalBK, List.map_cons, List.sum_cons, SNat.toReal, hlsum, one_pow, mul_one,
            div_pow, show (Q : ℝ) ^ 17 = (Q : ℝ) ^ (17 - (b + k)) * (Q : ℝ) ^ b * (Q : ℝ) ^ k by
              rw [← pow_add, ← pow_add]; congr 1; omega]
          field_simp [pow_ne_zero b hQ_ne, pow_ne_zero k hQ_ne]
          ring
  rcases hgo c1d hbd 0 0 0 (fun _ _ _ => 0) (fun _ _ _ => 0) (HasRep.zero 17) (HasRep.zero 17) with
    ⟨fp, fn, hfp, hfn, heq⟩
  exact ⟨fp, fn, hfp, hfn, fun _ => trivial, fun hQ => by simpa using heq hQ⟩

private lemma dotW_eq (eds : List Nat) (j a_v b_v qv : Nat) :
    dotW eds j a_v b_v qv = dotW.go j a_v b_v qv 0 eds 0 := rfl

private lemma dotW_hasRep (j a_v b_v qv : Nat) :
    ∀ (d0 : Nat) (eps ens ebs : List Nat) (fps fns : List (ℝ → ℝ → ℝ → ℝ)),
      eps.length = ens.length → ens.length = ebs.length →
      eps.length = fps.length → fps.length = fns.length →
      (∀ k < eps.length, HasRep 17 (ebs.getD k 0) (eps.getD k 0) (fps.getD k fun _ _ _ => 0)) →
      (∀ k < eps.length, HasRep 17 (ebs.getD k 0) (ens.getD k 0) (fns.getD k fun _ _ _ => 0)) →
      ∀ (ap an ab : Nat) (fap fan : ℝ → ℝ → ℝ → ℝ),
        HasRep 17 ab ap fap → HasRep 17 ab an fan →
        ∃ fp fn : ℝ → ℝ → ℝ → ℝ,
          HasRep 17 (dotW.go j a_v b_v qv d0 ebs ab) (dotW.go j a_v b_v qv d0 eps ap) fp ∧
          HasRep 17 (dotW.go j a_v b_v qv d0 ebs ab) (dotW.go j a_v b_v qv d0 ens an) fn ∧
          ∀ l0 l1 l2 : ℝ,
            fp l0 l1 l2 - fn l0 l1 l2 = (fap l0 l1 l2 - fan l0 l1 l2) +
              ∑ k ∈ Finset.range eps.length,
                ((vWeight (d0 + k) j a_v b_v qv : Nat) : ℝ) *
                  ((fps.getD k fun _ _ _ => 0) l0 l1 l2 - (fns.getD k fun _ _ _ => 0) l0 l1 l2) := by
  intro d0 eps
  induction eps generalizing d0 with
  | nil =>
    intro ens ebs fps fns h1 h2 h3 h4 _ _ ap an ab fap fan hap han
    have he1 : ens = [] := List.eq_nil_of_length_eq_zero h1.symm
    have he2 : ebs = [] := List.eq_nil_of_length_eq_zero (h1.trans h2).symm
    subst he1; subst he2
    exact ⟨fap, fan, hap, han, fun _ _ _ => by simp⟩
  | cons ep r_ep ih =>
    intro ens ebs fps fns h1 h2 h3 h4 hps hns ap an ab fap fan hap han
    cases ens with
    | nil => simp at h1
    | cons en r_en =>
      cases ebs with
      | nil => simp at h2
      | cons eb r_eb =>
        cases fps with
        | nil => simp at h3
        | cons fp0 r_fp =>
          cases fns with
          | nil => simp at h4
          | cons fn0 r_fn =>
            have h0p : HasRep 17 eb ep fp0 := by simpa using hps 0 (by simp)
            have h0n : HasRep 17 eb en fn0 := by simpa using hns 0 (by simp)
            have hrp : ∀ k < r_ep.length, HasRep 17 (r_eb.getD k 0) (r_ep.getD k 0) (r_fp.getD k fun _ _ _ => 0) :=
              fun k hk => by simpa using hps (k + 1) (by simp; omega)
            have hrn : ∀ k < r_ep.length, HasRep 17 (r_eb.getD k 0) (r_en.getD k 0) (r_fn.getD k fun _ _ _ => 0) :=
              fun k hk => by simpa using hns (k + 1) (by simp; omega)
            by_cases hw : Nat.beq (vWeight d0 j a_v b_v qv) 0 = true
            · rcases ih (Nat.add d0 1) r_en r_eb r_fp r_fn (by simpa using h1) (by simpa using h2)
                (by simpa using h3) (by simpa using h4) hrp hrn ap an ab fap fan hap han with
                ⟨fp, fn, hfp, hfn, heq⟩
              refine ⟨fp, fn, ?_, ?_, fun l0 l1 l2 => ?_⟩
              · simpa [dotW.go, hw] using hfp
              · simpa [dotW.go, hw] using hfn
              · rw [heq, List.length_cons, Finset.sum_range_succ']
                simp only [Nat.beq_eq.mp hw, Nat.cast_zero, zero_mul, add_zero, List.getD_cons_succ]
                congr 1; refine Finset.sum_congr rfl fun k _ => by
                  rw [show Nat.add d0 1 + k = d0 + (k + 1) by simp [Nat.add_eq]; omega]
            · have hwf : Nat.beq (vWeight d0 j a_v b_v qv) 0 = false := by
                cases hc : Nat.beq (vWeight d0 j a_v b_v qv) 0 <;> simp_all
              set w := vWeight d0 j a_v b_v qv
              rcases ih (Nat.add d0 1) r_en r_eb r_fp r_fn (by simpa using h1) (by simpa using h2)
                (by simpa using h3) (by simpa using h4) hrp hrn
                (ap + w * ep) (an + w * en) (ab + w * eb) _ _
                (hap.add (h0p.scaleN w)) (han.add (h0n.scaleN w)) with
                ⟨fp, fn, hfp, hfn, heq⟩
              refine ⟨fp, fn, ?_, ?_, fun l0 l1 l2 => ?_⟩
              · change HasRep 17 (if Nat.beq w 0 = true then dotW.go j a_v b_v qv (Nat.add d0 1) r_eb ab
                    else dotW.go j a_v b_v qv (Nat.add d0 1) r_eb (Nat.add ab (Nat.mul w eb)))
                  (if Nat.beq w 0 = true then dotW.go j a_v b_v qv (Nat.add d0 1) r_ep ap
                    else dotW.go j a_v b_v qv (Nat.add d0 1) r_ep (Nat.add ap (Nat.mul w ep))) fp
                simp only [hwf, Bool.false_eq_true, ↓reduceIte]
                exact hfp
              · change HasRep 17 (if Nat.beq w 0 = true then dotW.go j a_v b_v qv (Nat.add d0 1) r_eb ab
                    else dotW.go j a_v b_v qv (Nat.add d0 1) r_eb (Nat.add ab (Nat.mul w eb)))
                  (if Nat.beq w 0 = true then dotW.go j a_v b_v qv (Nat.add d0 1) r_en an
                    else dotW.go j a_v b_v qv (Nat.add d0 1) r_en (Nat.add an (Nat.mul w en))) fn
                simp only [hwf, Bool.false_eq_true, ↓reduceIte]
                exact hfn
              · rw [heq, List.length_cons, Finset.sum_range_succ']
                simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
                have htail : ∑ k ∈ Finset.range r_ep.length,
                    ((vWeight (Nat.add d0 1 + k) j a_v b_v qv : Nat) : ℝ) *
                      ((r_fp.getD k fun _ _ _ => 0) l0 l1 l2 - (r_fn.getD k fun _ _ _ => 0) l0 l1 l2) =
                    ∑ k ∈ Finset.range r_ep.length,
                    ((vWeight (d0 + (k + 1)) j a_v b_v qv : Nat) : ℝ) *
                      ((r_fp.getD k fun _ _ _ => 0) l0 l1 l2 - (r_fn.getD k fun _ _ _ => 0) l0 l1 l2) :=
                  Finset.sum_congr rfl fun k _ => by
                    rw [show Nat.add d0 1 + k = d0 + (k + 1) by simp [Nat.add_eq]; omega]
                rw [htail]; ring

private lemma sum_pow17_pos_pack {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    0 < a ^ 17 + b ^ 17 + c ^ 17 := by
  have h0 : 0 ≤ a ^ 17 := pow_nonneg ha 17
  have h1 : 0 ≤ b ^ 17 := pow_nonneg hb 17
  have h2 : 0 ≤ c ^ 17 := pow_nonneg hc 17
  by_cases ha0 : 0 < a
  · linarith [pow_pos ha0 17]
  · by_cases hb0 : 0 < b
    · linarith [pow_pos hb0 17]
    · linarith [pow_pos (show 0 < c by linarith) 17]

theorem chart1_leaf_ed_neg
    (a_v b_v qv Q s0 s1 s2 r0 r1 r2 : Nat)
    (hqv : 0 < qv) (hab : a_v < b_v) (hQ : 0 < Q)
    (hchk : checkLeafEd a_v b_v qv Q s0 s1 s2 r0 r1 r2 = true)
    {y0 y1 y2 l0 l1 l2 : ℝ}
    (hy0 : (21 : ℝ) / 10 ≤ y0)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1)
    (hv_lo : (a_v : ℝ) / (qv : ℝ) ≤ ((441 : ℝ) / 100) / (y0 ^ 2))
    (hv_hi : ((441 : ℝ) / 100) / (y0 ^ 2) ≤ (b_v : ℝ) / (qv : ℝ))
    (hS : y1 ^ 2 / y0 ^ 2 = ((s0 : ℝ) * l0 + (s1 : ℝ) * l1 + (s2 : ℝ) * l2) / (Q : ℝ))
    (hR : y2 ^ 2 / y0 ^ 2 = ((r0 : ℝ) * l0 + (r1 : ℝ) * l1 + (r2 : ℝ) * l2) / (Q : ℝ)) :
    P_monom_scaled y0 y1 y2 < 0 := by
  have hy0_pos : (0 : ℝ) < y0 := by linarith
  have hqv_pos : (0 : ℝ) < (qv : ℝ) := Nat.cast_pos.mpr hqv
  set v : ℝ := ((441 : ℝ) / 100) / (y0 ^ 2)
  set S : ℝ := y1 ^ 2 / y0 ^ 2
  set R : ℝ := y2 ^ 2 / y0 ^ 2
  set t : ℝ := ((qv : ℝ) * v - (a_v : ℝ)) / ((b_v : ℝ) - (a_v : ℝ))
  have hdiff_pos : (0 : ℝ) < (b_v : ℝ) - (a_v : ℝ) := by
    have : (a_v : ℝ) < (b_v : ℝ) := Nat.cast_lt.mpr hab; linarith
  have ht0 : 0 ≤ t := by
    have h1 : (a_v : ℝ) ≤ (qv : ℝ) * v := by
      have := mul_le_mul_of_nonneg_left hv_lo (le_of_lt hqv_pos)
      rwa [mul_div_cancel₀ _ hqv_pos.ne'] at this
    exact div_nonneg (by linarith) (le_of_lt hdiff_pos)
  have ht1 : t ≤ 1 := by
    have h2 : (qv : ℝ) * v ≤ (b_v : ℝ) := by
      have := mul_le_mul_of_nonneg_left hv_hi (le_of_lt hqv_pos)
      rwa [mul_div_cancel₀ _ hqv_pos.ne'] at this
    exact (div_le_one hdiff_pos).mpr (by linarith)
  have h1t : 0 ≤ 1 - t := by linarith
  let LencS := s0 + (s1 * Y_MUL + s2 * X_MUL)
  let LencR := r0 + (r1 * Y_MUL + r2 * X_MUL)
  let QU := Q * U_BASE
  let sSum := s0 + (s1 + s2)
  let rSum := r0 + (r1 + r2)
  let q3 := 3 * Q
  let sp := powList LencS 17
  let rp := powList LencR 17
  let qup := powList QU 17
  let ep := evalDegList true sp rp qup c1ByDeg
  let en := evalDegList false sp rp qup c1ByDeg
  let eb := evalDegBndList sSum rSum q3 c1ByDeg
  have hbuild : ∀ (ls : List (List (Nat × Nat × SNat))),
      (∀ es ∈ ls, ∀ e ∈ es, e.1 + e.2.1 ≤ 17) →
      ∃ (fps fns : List (ℝ → ℝ → ℝ → ℝ)),
        (evalDegList true sp rp qup ls).length = ls.length ∧
        (evalDegList false sp rp qup ls).length = ls.length ∧
        (evalDegBndList sSum rSum q3 ls).length = ls.length ∧
        fps.length = ls.length ∧ fns.length = ls.length ∧
        (∀ k < ls.length, HasRep 17 ((evalDegBndList sSum rSum q3 ls).getD k 0)
          ((evalDegList true sp rp qup ls).getD k 0) (fps.getD k fun _ _ _ => 0)) ∧
        (∀ k < ls.length, HasRep 17 ((evalDegBndList sSum rSum q3 ls).getD k 0)
          ((evalDegList false sp rp qup ls).getD k 0) (fns.getD k fun _ _ _ => 0)) ∧
        (∀ k < ls.length,
          (fps.getD k fun _ _ _ => 0) l0 l1 l2 - (fns.getD k fun _ _ _ => 0) l0 l1 l2 =
            (Q : ℝ) ^ 17 * evalBK (ls.getD k []) S R) := by
    intro ls
    induction ls with
    | nil =>
      intro _; exact ⟨[], [], rfl, rfl, rfl, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons es rest ih =>
      intro hls
      have h0 := hasRep_snat_pair Q s0 s1 s2 r0 r1 r2 es (hls es List.mem_cons_self) l0 l1 l2 hlsum
      rcases h0 with ⟨fp0, fn0, hfp0, hfn0, _, heq0⟩
      rcases ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) with
        ⟨rfp, rfn, hl1, hl2, hl3, hl4, hl5, hrp, hrn, hreq⟩
      refine ⟨fp0 :: rfp, fn0 :: rfn,
        by simp [evalDegList, hl1], by simp [evalDegList, hl2], by simp [evalDegBndList, hl3],
        by simp [hl4], by simp [hl5],
        fun k hk => by
          cases k with
          | zero => exact hfp0
          | succ k' => exact hrp k' (Nat.lt_of_succ_lt_succ hk),
        fun k hk => by
          cases k with
          | zero => exact hfn0
          | succ k' => exact hrn k' (Nat.lt_of_succ_lt_succ hk),
        fun k hk => by
          cases k with
          | zero => simpa [hS, hR] using heq0 hQ
          | succ k' => exact hreq k' (Nat.lt_of_succ_lt_succ hk)⟩
  have hbd_all : ∀ es ∈ c1ByDeg, ∀ e ∈ es, e.1 + e.2.1 ≤ 17 := by
    intro es hes e he
    rcases List.mem_iff_getElem.mp hes with ⟨d, hd, rfl⟩
    have hlen : c1ByDeg.length = 18 := by decide +kernel
    have hchk_d := c1ByDeg_check_all d (by omega)
    simp only [checkC1ByDegSlice, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.add_eq] at hchk_d
    have he' : e ∈ c1ByDeg.getD d [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; exact he
    have := hchk_d.1 e he'; have hle : e.1 + e.2.1 ≤ d := by simpa using this
    omega
  rcases hbuild c1ByDeg hbd_all with ⟨fps, fns, hle1, hle2, hle3, hlf1, hlf2, hrp, hrn, hreq⟩
  have hlen18 : c1ByDeg.length = 18 := by decide +kernel
  have hslice_neg : ∀ j ∈ Finset.range 18,
      (Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R) < 0 := by
    intro j hj
    have hj' : j < 18 := Finset.mem_range.mp hj
    simp only [checkLeafEd, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq,
      Nat.add_eq, Nat.mul_eq] at hchk
    rcases hchk j hj' with ⟨hbnd_lt, hneg_tri⟩
    have hlen_ep : ep.length = c1ByDeg.length := hle1
    have hlen_en : en.length = c1ByDeg.length := hle2
    have hlen_eb : eb.length = c1ByDeg.length := hle3
    have h12 : ep.length = en.length := hlen_ep.trans hlen_en.symm
    have h23 : en.length = eb.length := hlen_en.trans hlen_eb.symm
    have h1f : ep.length = fps.length := hlen_ep.trans hlf1.symm
    have hff : fps.length = fns.length := hlf1.trans hlf2.symm
    rcases dotW_hasRep j a_v b_v qv 0 ep en eb fps fns
      h12 h23 h1f hff
      (fun k hk => hrp k (hlen_ep ▸ hk))
      (fun k hk => hrn k (hlen_ep ▸ hk))
      0 0 0 (fun _ _ _ => 0) (fun _ _ _ => 0)
      (HasRep.zero 17) (HasRep.zero 17) with ⟨fp, fn, hfp, hfn, hdiff⟩
    have hbnd_go : dotW.go j a_v b_v qv 0 eb 0 < X_MUL := by
      rw [← dotW_eq]; exact hbnd_lt
    have hlt_all := allNegTri_sound (dotW ep j a_v b_v qv) (dotW en j a_v b_v qv) hneg_tri
    rcases hfp with ⟨cp, hsp, hpp, hfp_eq⟩
    rcases hfn with ⟨cn, hsn, hpn, hfn_eq⟩
    have hval_eq :
        (Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R) =
        evalCoeff 17 cp l0 l1 l2 - evalCoeff 17 cn l0 l1 l2 := by
      rw [← hfp_eq, ← hfn_eq, hdiff, sub_self, zero_add, Finset.mul_sum]
      rw [show ep.length = 18 by omega]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' : d < 18 := Finset.mem_range.mp hd
      rw [Nat.zero_add, hreq d (by omega)]; ring
    rw [hval_eq]
    have hle_sum : evalCoeff 17 cp l0 l1 l2 - evalCoeff 17 cn l0 l1 l2 ≤
        -(∑ i ∈ Finset.range 18, ∑ k ∈ Finset.range (18 - i), l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k) := by
      unfold evalCoeff
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hi' : i < 18 := Finset.mem_range.mp hi
      have hk' : k < 18 - i := Finset.mem_range.mp hk
      have hlp : lane (dotW ep j a_v b_v qv) i k = cp i k := by
        rw [dotW_eq, hpp]
        exact lane_packPoly 17 (dotW.go j a_v b_v qv 0 eb 0) cp (le_refl 17) hsp hbnd_go i k (by omega) (by omega)
      have hln : lane (dotW en j a_v b_v qv) i k = cn i k := by
        rw [dotW_eq, hpn]
        exact lane_packPoly 17 (dotW.go j a_v b_v qv 0 eb 0) cn (le_refl 17) hsn hbnd_go i k (by omega) (by omega)
      have hlt_ik : cp i k < cn i k := by rw [← hlp, ← hln]; exact hlt_all i hi' k hk'
      have hreal : (cp i k : ℝ) - (cn i k : ℝ) ≤ -1 := by
        have : cp i k + 1 ≤ cn i k := hlt_ik
        have hr : (cp i k : ℝ) + 1 ≤ (cn i k : ℝ) := by exact_mod_cast this
        linarith
      have hmn : 0 ≤ l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k :=
        mul_nonneg (mul_nonneg (pow_nonneg hl0 _) (pow_nonneg hl1 _)) (pow_nonneg hl2 _)
      calc (cp i k : ℝ) * l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k -
              (cn i k : ℝ) * l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k
          = ((cp i k : ℝ) - (cn i k : ℝ)) * (l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k) := by ring
        _ ≤ (-1) * (l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k) := mul_le_mul_of_nonneg_right hreal hmn
        _ = -(l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k) := by ring
    have hpos : 0 < ∑ i ∈ Finset.range 18, ∑ k ∈ Finset.range (18 - i), l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k := by
      let fi : Nat → ℝ := fun i => ∑ k ∈ Finset.range (18 - i), l0 ^ (17 - i - k) * l1 ^ i * l2 ^ k
      have hfi_nn : ∀ i ∈ Finset.range 18, 0 ≤ fi i := fun i _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pow_nonneg hl0 _) (pow_nonneg hl1 _)) (pow_nonneg hl2 _)
      have hsub : ({0, 17} : Finset Nat) ⊆ Finset.range 18 := by decide +kernel
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fi) hsub (fun i hi _ => hfi_nn i hi)
      rw [Finset.sum_pair (by decide +kernel : (0 : Nat) ≠ 17)] at hpair
      have hf17 : fi 17 = l1 ^ 17 := by simp [fi]
      have hf0_ge : l0 ^ 17 + l2 ^ 17 ≤ fi 0 := by
        let fk : Nat → ℝ := fun k => l0 ^ (17 - k) * l2 ^ k
        have hfk : fi 0 = ∑ k ∈ Finset.range 18, fk k := by simp [fi, fk]
        rw [hfk]
        have hpp := Finset.sum_le_sum_of_subset_of_nonneg (f := fk) hsub (fun k _ _ =>
          mul_nonneg (pow_nonneg hl0 _) (pow_nonneg hl2 _))
        rw [Finset.sum_pair (by decide +kernel : (0 : Nat) ≠ 17)] at hpp
        simpa [fk] using hpp
      exact lt_of_lt_of_le (sum_pow17_pos_pack hl0 hl1 hl2 hlsum)
        (le_trans (show l0 ^ 17 + l1 ^ 17 + l2 ^ 17 ≤ fi 0 + fi 17 by
          have hstep : l0 ^ 17 + l2 ^ 17 + l1 ^ 17 ≤ fi 0 + l1 ^ 17 :=
            add_le_add hf0_ge (le_refl (l1 ^ 17))
          rw [hf17, show l0 ^ 17 + l1 ^ 17 + l2 ^ 17 = l0 ^ 17 + l2 ^ 17 + l1 ^ 17 by ring]
          exact hstep) hpair)
    exact lt_of_le_of_lt hle_sum (neg_lt_zero.mpr hpos)
  have hscale_eq :
      (Q : ℝ) ^ 17 * ((qv : ℝ) ^ 17 * ((100 * v) ^ 17 * P_monom_scaled y0 y1 y2)) =
      ∑ j ∈ Finset.range 18,
        ((Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R)) *
          t ^ j * (1 - t) ^ (17 - j) := by
    rw [← evalC1ByDeg_eq_P_monom_scaled hy0_pos.ne']
    rw [vLift_sound a_v b_v qv hqv hab S R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ 17 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbvs := by
      have : evalBK (buildVSlice j a_v b_v qv) S R =
          ∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R := by
        have hgo : ∀ (d0 : Nat) (ls : List (List (Nat × Nat × SNat))), d0 + ls.length ≤ 18 →
            evalBK (buildVSlice.go j a_v b_v qv d0 ls) S R =
              ∑ k ∈ Finset.range ls.length,
                ((vWeight (d0 + k) j a_v b_v qv : Nat) : ℝ) * evalBK (ls.getD k []) S R := by
          intro d0 ls; induction ls generalizing d0 with
          | nil => intro _; simp [buildVSlice.go, evalBK]
          | cons es rest ih =>
            intro hl; simp only [buildVSlice.go, List.length_cons, Finset.sum_range_succ']
            have hr : Nat.add d0 1 + rest.length ≤ 18 := by simp [List.length_cons, Nat.add_eq] at hl ⊢; omega
            have ht : ∑ k ∈ Finset.range rest.length, ((vWeight (Nat.add d0 1 + k) j a_v b_v qv : Nat) : ℝ) * evalBK (rest.getD k []) S R =
                ∑ k ∈ Finset.range rest.length, ((vWeight (d0 + (k + 1)) j a_v b_v qv : Nat) : ℝ) * evalBK ((es :: rest).getD (k + 1) []) S R :=
              Finset.sum_congr rfl fun k _ => by simp [show Nat.add d0 1 + k = d0 + (k + 1) by simp [Nat.add_eq]; omega]
            by_cases hw : Nat.beq (vWeight d0 j a_v b_v qv) 0 = true
            · simp only [hw, ↓reduceIte]; rw [ih _ hr, ht, Nat.add_zero, Nat.beq_eq.mp hw]; simp
            · have hwf : Nat.beq (vWeight d0 j a_v b_v qv) 0 = false := by cases hc : Nat.beq (vWeight d0 j a_v b_v qv) 0 <;> simp_all
              simp only [hwf, Bool.false_eq_true, ↓reduceIte]
              have happ : ∀ l1 l2, evalBK (l1 ++ l2) S R = evalBK l1 S R + evalBK l2 S R := fun _ _ => by simp [evalBK]
              have hsc : ∀ w es', evalBK (scaleBK w es') S R = (w : ℝ) * evalBK es' S R := by
                intro w es'; induction es' with
                | nil => simp [scaleBK, evalBK]
                | cons e r ihr => rcases e with ⟨b, k, c⟩; simp only [scaleBK, List.map_cons, evalBK, List.sum_cons, snatScaleN_toReal] at ihr ⊢; rw [ihr]; ring
              rw [happ, hsc, ih _ hr, ht]; simp only [Nat.add_zero, List.getD_cons_zero]; ring
        unfold buildVSlice; rw [hgo 0 c1ByDeg (by omega), hlen18]; simp only [Nat.zero_add]
      exact this
    rw [← hbvs]; ring
  have hsum_neg :
      (∑ j ∈ Finset.range 18,
        ((Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R)) *
          t ^ j * (1 - t) ^ (17 - j)) < 0 := by
    by_cases htpos : 0 < t
    · have h17 : (17 : Nat) ∈ Finset.range 18 := by decide +kernel
      have hle_sum := Finset.sum_le_sum (s := Finset.range 18) fun j hj =>
        show ((Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R)) *
            t ^ j * (1 - t) ^ (17 - j) ≤
          if j = 17 then ((Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d 17 a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R)) * t ^ 17 else 0 by
          by_cases h : j = 17
          · subst h; simp
          · simp only [h, ↓reduceIte]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hslice_neg j hj)) (pow_nonneg ht0 _))
              (pow_nonneg h1t _)
      simp only [Finset.sum_ite_eq', h17, ↓reduceIte] at hle_sum
      exact lt_of_le_of_lt hle_sum (mul_neg_of_neg_of_pos (hslice_neg 17 h17) (pow_pos htpos 17))
    · have h0 : (0 : Nat) ∈ Finset.range 18 := by decide +kernel
      have h1t_pos : 0 < 1 - t := by linarith
      have hle_sum := Finset.sum_le_sum (s := Finset.range 18) fun j hj =>
        show ((Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d j a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R)) *
            t ^ j * (1 - t) ^ (17 - j) ≤
          if j = 0 then ((Q : ℝ) ^ 17 * (∑ d ∈ Finset.range 18, ((vWeight d 0 a_v b_v qv : Nat) : ℝ) * evalBK (c1ByDeg.getD d []) S R)) * (1 - t) ^ 17 else 0 by
          by_cases h : j = 0
          · subst h; simp
          · simp only [h, ↓reduceIte]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hslice_neg j hj)) (pow_nonneg ht0 _))
              (pow_nonneg h1t _)
      simp only [Finset.sum_ite_eq', h0, ↓reduceIte] at hle_sum
      exact lt_of_le_of_lt hle_sum (mul_neg_of_neg_of_pos (hslice_neg 0 h0) (pow_pos h1t_pos 17))
  have hpos_pref : (0 : ℝ) < (Q : ℝ) ^ 17 * ((qv : ℝ) ^ 17 * (100 * v) ^ 17) := by
    have hv_pos : (0 : ℝ) < v := div_pos (by norm_num) (sq_pos_of_pos hy0_pos)
    positivity
  have hmul_neg : (Q : ℝ) ^ 17 * ((qv : ℝ) ^ 17 * (100 * v) ^ 17) * P_monom_scaled y0 y1 y2 < 0 := by
    have : (Q : ℝ) ^ 17 * ((qv : ℝ) ^ 17 * (100 * v) ^ 17) * P_monom_scaled y0 y1 y2 =
      (Q : ℝ) ^ 17 * ((qv : ℝ) ^ 17 * ((100 * v) ^ 17 * P_monom_scaled y0 y1 y2)) := by ring
    rw [this, hscale_eq]; exact hsum_neg
  exact (mul_neg_iff.mp hmul_neg).resolve_right (fun h => not_lt.mpr hpos_pref.le h.1) |>.2

end Tet
