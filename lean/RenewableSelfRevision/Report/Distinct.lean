import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

noncomputable section
namespace RenewableSelfRevision.Report
open Finset
open scoped Classical

variable {ι : Type*} (w : ι → ℝ)

def products (s : Finset ι) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ i ∈ s, w i * products (s.erase i) n

theorem products_nonneg (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (n : ℕ) :
    0 ≤ products w s n := by
  induction n generalizing s with
  | zero => simp [products]
  | succ n ih => exact sum_nonneg fun i _ => mul_nonneg (hw i) (ih _)

theorem products_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (n : ℕ) :
    products w (insert i s) (n+1) =
      products w s (n+1)+(n+1:ℝ)*w i*products w s n := by
  induction n generalizing s with
  | zero =>
    simp [products,sum_insert hi,add_comm]
  | succ n ih =>
    rw [products, sum_insert hi, erase_insert hi]
    conv_rhs => lhs; rw [products]
    have he : (∑ j ∈ s, w j * products w ((insert i s).erase j) (n+1)) =
        (∑ j ∈ s, w j * products w (s.erase j) (n+1)) +
          (n+1:ℝ)*w i*products w s (n+1) := by
      conv_rhs => rhs; rhs; rw [products]
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hn : i ≠ j := by rintro rfl; contradiction
      rw [erase_insert_of_ne hn, ih (by simp [hi])]
      ring
    rw [he,Nat.cast_succ]
    ring

theorem deletion (s : Finset ι) (n : ℕ) :
    (∑ i ∈ s, products w (s.erase i) n) = (s.card - (n:ℝ))*products w s n := by
  cases n with
  | zero => simp [products]
  | succ n =>
    have he : (∑ _i ∈ s, products w s (n+1)) =
        (∑ i ∈ s, products w (s.erase i) (n+1)) +
          (n+1:ℝ)*products w s (n+1) := by
      conv_rhs => rhs; rhs; rw [products]
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hh := products_insert w (notMem_erase i s) n
      rw [insert_erase hi,mul_assoc] at hh
      exact hh
    rw [sum_const,nsmul_eq_mul] at he
    rw [Nat.cast_succ]
    linarith

theorem deletion_reverses (hw : ∀ i, 0 ≤ w i) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (n : ℕ) :
    (w i - w j)*(products w (s.erase i) n - products w (s.erase j) n) ≤ 0 := by
  by_cases hn : i=j
  · simp [hn]
  cases n with
  | zero => simp [products]
  | succ n =>
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hn,hj⟩
    have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hn,hi⟩
    have x := products_insert w (notMem_erase j (s.erase i)) n
    have y := products_insert w (notMem_erase i (s.erase j)) n
    have he : (s.erase i).erase j = (s.erase j).erase i := by
      ext k
      simp only [mem_erase]
      tauto
    rw [insert_erase hj', he] at x
    rw [insert_erase hi'] at y
    rw [x,y]
    have h := mul_nonneg (mul_nonneg (sq_nonneg (w i-w j)) (show (0:ℝ) ≤ n+1 by positivity))
      (products_nonneg w hw ((s.erase j).erase i) n)
    linarith


theorem one_draw (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (n : ℕ) :
    s.card*products w s (n+1) ≤ (∑ i ∈ s, w i)*((s.card-(n:ℝ))*products w s n) := by
  let z := fun i => products w (s.erase i) n
  have hh : ∀ i ∈ s, (s.card:ℝ)*w i*z i + (∑ j ∈ s, w j*z j) ≤
      w i*(∑ j ∈ s, z j) + (∑ j ∈ s, w j)*z i := by
    intro i hi
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const, mul_sum,sum_mul, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    unfold z
    linarith only [deletion_reverses w hw hi hj n]
  have hs := sum_le_sum hh
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,mul_assoc, ← mul_sum, ← sum_mul] at hs
  rw [← deletion,products]
  change s.card*(∑ j ∈ s, w j*z j) ≤ (∑ i ∈ s, w i)*(∑ i ∈ s, z i)
  linarith

theorem distinct_bound (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (n : ℕ)
    (hn : n ≤ s.card) :
    products w s n / s.card.descFactorial n ≤ ((∑ i ∈ s, w i)/s.card)^n := by
  induction n with
  | zero => simp [products]
  | succ n ih =>
    have hsn : (0:ℝ) < s.card - (n:ℝ) := sub_pos.mpr (by exact_mod_cast hn)
    have hs : (0:ℝ) < s.card := by linarith
    have hc : (0:ℝ) < ↑(s.card.descFactorial n) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show n ≤ s.card by omega))
    have hq : 0 ≤ (∑ i ∈ s,w i)/s.card := div_nonneg
      (sum_nonneg fun i _ => hw i) hs.le
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) hq)
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (show n ≤ s.card by omega)]
    field_simp
    linarith only [one_draw w hw s n]

end RenewableSelfRevision.Report
