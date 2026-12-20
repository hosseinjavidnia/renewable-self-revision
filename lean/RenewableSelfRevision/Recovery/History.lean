import RenewableSelfRevision.Recovery.Cycle
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Cycle
variable [IsProbabilityMeasure μ] (T : ∀ s b, Row i μ n s b)
variable (E : Bool → Bool → Set Ω)

abbrev Step := Bool → Bool → ℝ
def given (b s t : Bool) := cell T E s (xor s b) t
def step (M : Step) (f : Bool → ℝ) (s : Bool) := ∑ t, M s t*f t
def word : List Bool → Bool → ℝ
  | [] => 1
  | b::w => step (given T E b) (word w)
def flow (M : Step) : ℕ → Bool → ℝ
  | 0 => 1
  | k+1 => step M (flow M k)

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

omit [IsProbabilityMeasure μ] in
theorem fresh (s t : Bool) :
    paid T E s t = (given T E false s t + given T E true s t)/2 := by
  cases s <;>simp [given,paid,add_comm]

omit [IsProbabilityMeasure μ] in
theorem step_sum (M : Step) (ws : List (List Bool)) (s : Bool) :
    (ws.map fun w => step M (word T E w) s).sum =
      step M (fun t => (ws.map fun w => word T E w t).sum) s := by
  induction ws with
  | nil => simp [step]
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [step,mul_add];ring

omit [IsProbabilityMeasure μ] in
theorem average (k : ℕ) (s : Bool) :
    ((words k).map fun w => word T E w s).sum = 2^k * flow (paid T E) k s := by
  induction k generalizing s with
  | zero => simp [words,word,flow]
  | succ k ih =>
    rw [words,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def,word]
    rw [step_sum,step_sum,flow,pow_succ]
    simp only [ih,step,Fintype.sum_bool,fresh]
    ring

omit [IsProbabilityMeasure μ] in
theorem exact_reversal (k : ℕ) (s : Bool) :
    flow (fun s t => given T E true s t/2) k s =
      (1/2)^k * word T E (List.replicate k true) s := by
  induction k generalizing s with
  | zero => simp [word,flow]
  | succ k ih =>
    rw [flow,List.replicate_succ,word,pow_succ]
    simp only [step,Fintype.sum_bool,ih]
    ring

theorem uniform (h : Closed T E) (w : List Bool) (s : Bool) :
    i.strong^w.length ≤ word T E w s ∧ word T E w s ≤ i.upper^w.length := by
  have hp := i.bounds.1.trans i.bounds.2.1
  have hu : 0 < i.upper := by cases i <;>norm_num [Plant.upper]
  induction w generalizing s with
  | nil => simp [word]
  | cons b w ih =>
    have hn (t : Bool) : 0 ≤ given T E b s t := measureReal_nonneg
    have hh := covered T h s (xor s b)
    rw [←split T h] at hh
    change i.strong < ∑ t, given T E b s t ∧ ∑ t, given T E b s t ≤ i.upper at hh
    rw [word,List.length_cons,pow_succ',pow_succ']
    constructor
    · refine (mul_le_mul_of_nonneg_right hh.1.le (pow_nonneg hp.le _)).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih t).1 (hn t)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.2 (pow_nonneg hu.le _))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih t).2 (hn t)

theorem all_changed (h : Closed T E) (k : ℕ) (s : Bool) :
    (i.lower/2)^k ≤ flow (fun s t => given T E true s t/2) k s := by
  rw [exact_reversal,div_eq_mul_inv,mul_comm i.lower,mul_pow,one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh := (uniform T E h (List.replicate k true) s).1
  rw [List.length_replicate] at hh
  exact (pow_le_pow_left₀ i.bounds.1.le i.bounds.2.1.le _).trans hh

end Cycle
end RenewableSelfRevision.Recovery
