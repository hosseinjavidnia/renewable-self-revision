import RenewableSelfRevision.Supply.Critical
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Normed.Group.Tannery

/-! All orders are certified by absolutely summable finite differences.
Multiplication here is ordinary convolution, on the sampled time scale. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Filter Topology
open scoped Classical

def pole (k : ℕ) (f : ℝ⟦X⟧) (c : ℝ) :=
  HasSum (fun n => coeff n ((1-X)^k * f)) c

namespace pole
variable {k m : ℕ} {a b : ℝ} {f g : ℝ⟦X⟧}

theorem init : pole 0 f a ↔ HasSum (fun n => coeff n f) a := by simp [pole]

theorem series {u : ℕ → ℝ} (h : HasSum u a) : pole 0 (mk u) a := by
  simpa only [init,coeff_mk]

theorem zero (k : ℕ) : pole k 0 0 := by simp [pole]; exact hasSum_zero

theorem one : pole 0 1 1 := by simp [init,coeff_one]; exact hasSum_ite_eq 0 1

theorem shift : pole 0 X 1 := by simp [init,coeff_X]; exact hasSum_ite_eq 1 1

theorem add (h : pole k f a) (l : pole k g b) : pole k (f+g) (a+b) := by
  simpa only [pole,mul_add,map_add] using HasSum.add h l

theorem sub (h : pole k f a) (l : pole k g b) : pole k (f-g) (a-b) := by
  simpa only [pole,mul_sub,map_sub] using HasSum.sub h l

theorem product (h : pole k f a) (l : pole m g b) : pole (k+m) (f*g) (a*b) := by
  unfold pole at *
  rw [pow_add,mul_mul_mul_comm]
  simp only [coeff_mul _ ((1-X)^k*f) ((1-X)^m*g)]
  have hs := summable_sum_mul_antidiagonal_of_summable_norm'
    h.summable.norm h.summable l.summable.norm l.summable
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.summable.norm l.summable.norm
  rw [h.tsum_eq,l.tsum_eq] at he
  rw [he]
  exact hs.hasSum

theorem delay (h : pole k f a) : pole k (X*f) a := by simpa using shift.product h

theorem scale (h : pole k f a) (c : ℝ) : pole k (C c * f) (c*a) := by
  unfold pole
  rw [mul_left_comm]
  simp only [coeff_C_mul]
  exact HasSum.mul_left c h

theorem higher (h : pole k f a) : pole (k+1) f 0 := by
  have hh : pole k (f-X*f) 0 := by simpa only [sub_self] using h.sub h.delay
  unfold pole at *
  rw [pow_succ,mul_assoc,sub_mul,one_mul]
  exact hh

theorem increase (h : pole k f a) (hk : k ≤ m) : pole m f (if k=m then a else 0) := by
  induction m,hk using Nat.le_induction with
  | base => simpa
  | succ m hm ih =>
    rw [if_neg (by omega)]
    exact ih.higher

theorem sum {I : Type*} (s : Finset I) {u : I → ℝ⟦X⟧} {w : I → ℝ}
    (h : ∀ i ∈ s, pole k (u i) (w i)) :
    pole k (∑ i ∈ s, u i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end pole
end RenewableSelfRevision.Supply
