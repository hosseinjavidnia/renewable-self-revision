import Mathlib.Tactic.Ring
import RenewableSelfRevision.Report.Plans
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RenewableSelfRevision.Report
open Finset Plan Device
open scoped Classical
set_option exponentiation.threshold 10000

variable {ι : Type*} [Fintype ι]

theorem charge_by_assignment {n d : ℝ} (hd : 0 < d) (hn : d ≤ n) {e : ℝ} (he : 0 ≤ e)
    (a : ℝ) :
    (n*a+e)/n = a + d/n*((d*a+e)/d-a) ∧ (n*a+e)/n ≤ (d*a+e)/d := by
  have hn' := hd.trans_le hn
  constructor
  · field_simp
    ring
  rw [div_le_div_iff₀ hn' hd]
  linarith [mul_le_mul_of_nonneg_left hn he]

theorem steady_floor {w p charge : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {a n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hreached : a ≤ ∑ i,w i*p i)
    (hpaid : ∀ i, p i*n*(97/100)*k ≤ charge i) :
    a*n*(97/100)*k ≤ ∑ i,w i*charge i := by
  have hh := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hpaid i) (hw i))
  simp only [← mul_assoc,← sum_mul] at hh
  exact le_trans (by gcongr) hh

theorem steady_strict {w p charge : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {a n k tol : ℝ} (hn : 0 < n) (hk : 0 < k)
    (ha : 0 < a) (ht : 0 < tol) (hreached : a ≤ ∑ i,w i*p i)
    (hpaid : ∀ i, p i*n*(97/100+tol)*k ≤ charge i) :
    a*n*(97/100)*k < ∑ i,w i*charge i := by
  have hh := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hpaid i) (hw i))
  simp only [← mul_assoc,← sum_mul] at hh
  refine lt_of_lt_of_le ?_ hh
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_right hreached hn.le) (by linarith) (by norm_num)
    (lt_of_lt_of_le (mul_pos ha hn) (mul_le_mul_of_nonneg_right hreached hn.le))) hk

theorem dry_stock :
    let B := R-1
    4*R+B = capacity X ∧ 3*R+B < capacity X ∧ R > B ∧
    3*R+B-P-2*R ≥ R ∧ 2*R+B-P-2*R < R ∧
    2*R+B-P ≥ R ∧ 3*R+B-P-R ≥ R := by decide

theorem growth_slot :
    2*2048*4+4*10000 < (8*10000:ℕ) ∧ 10^8 = (10^4*10000:ℕ) ∧
    2048*4 < (10000:ℕ) ∧ 36*K < 36*R := by decide

theorem wide_supply (p : Plan) (d : Device) :
    total p*capacity d + controller p + (240*units p+3)*P + 36*R + 1 + 4*R <
      supply p d ∧
    1 + (240*units p+3)*P < frameCap p * P := by
  cases p <;> cases d <;> decide

end RenewableSelfRevision.Report

