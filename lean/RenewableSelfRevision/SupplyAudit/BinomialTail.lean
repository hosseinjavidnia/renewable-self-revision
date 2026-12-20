import RenewableSelfRevision.SupplyAudit.Rank
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace RenewableSelfRevision.Supply.Orbit
open Finset PowerSeries Filter Topology
open scoped Classical
variable {u : ℕ → ℝ}

theorem fast.sum (h : fast u) : Summable u := by
  obtain ⟨r,C,hr,hl,_,he⟩ := h
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.le hl).mul_left C)
    (fun n => by rw [Real.norm_eq_abs]; exact he n)

theorem fast.tail (h : fast u) :
    fast (fun n => (∑ i ∈ range (n+1), u i) - ∑' i, u i) := by
  have hs := h.sum
  obtain ⟨r,C,hr,hl,hC,he⟩ := h
  have hp := sub_pos.mpr hl
  refine ⟨r,C*r*(1-r)⁻¹,hr,hl,by positivity,?_⟩
  intro n
  have ht := hs.sum_add_tsum_nat_add (n+1)
  dsimp only
  rw [←ht,sub_add_cancel_left,abs_neg,←Real.norm_eq_abs]
  have hg := (hasSum_geometric_of_lt_one hr.le hl).mul_left (C*r^(n+1))
  refine (tsum_of_norm_bounded hg (f:=fun i => u (i+(n+1))) ?_).trans_eq ?_
  · intro j
    rw [Real.norm_eq_abs,mul_assoc,←pow_add,Nat.add_comm (n+1)]
    exact he _
  rw [pow_succ]
  ring

def part (a : ℕ → ℝ) (k n : ℕ) := ∑ j ∈ range k, a j * (Nat.choose (n+j) j:ℝ)
def extend (a : ℕ → ℝ) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | j+1 => a j

theorem integrate (a : ℕ → ℝ) (k n : ℕ) (b : ℝ) :
    part (extend a b) (k+1) n = b + ∑ i ∈ range (n+1), part a k i := by
  rw [part,sum_range_succ',add_comm]
  simp only [extend,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,part]
  rw [sum_comm (s:=range (n+1))]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_sum,←Nat.cast_sum,Nat.sum_range_add_choose,Nat.add_assoc]

theorem telescope (f : ℝ⟦X⟧) (n : ℕ) :
    ∑ i ∈ range (n+1), coeffs ((1-X)*f) i = coeffs f n := by
  induction n with
  | zero => simp [coeffs,sub_mul]
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp [coeffs,sub_mul]

theorem extend_fast {f : ℝ⟦X⟧} {a : ℕ → ℝ} {k : ℕ}
    (h : fast (fun n => coeffs ((1-X)*f) n - part a k n)) :
    let b := ∑' n, (coeffs ((1-X)*f) n - part a k n)
    fast (fun n => coeffs f n - part (extend a b) (k+1) n) := by
  intro b
  convert h.tail using 1
  ext n
  rw [integrate,sum_sub_distrib,telescope]
  dsimp only [b]
  ring
end RenewableSelfRevision.Supply.Orbit
