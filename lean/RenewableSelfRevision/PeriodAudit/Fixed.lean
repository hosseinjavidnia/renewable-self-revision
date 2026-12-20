import RenewableSelfRevision.PeriodAudit.Alignment
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

open MeasureTheory
def oneStep (a b H s : ℝ) :=
  if s ≤ H then exp (a*s) else exp (a*H+b*(s-H))

variable {a b H s x β : ℝ}

theorem continuousStep (a b H : ℝ) : Continuous (oneStep a b H) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro r he
  change r = H at he
  simp [he]
theorem positiveStep (a b H s : ℝ) : 0 < oneStep a b H s := by
  unfold oneStep
  split <;> positivity

theorem scalarEnd (a b : ℝ) (hh : 0 < H) :
    oneStep a b H 0 = 1 ∧ oneStep a b H (2*H) = exp ((a+b)*H) := by
  simp only [oneStep,if_pos hh.le,mul_zero,exp_zero,if_neg (show ¬ 2*H ≤ H by linarith),true_and]
  congr 1; ring

theorem scalarFlow (a b H : ℝ) (hs : s ≠ H) :
    HasDerivAt (oneStep a b H) ((if s ≤ H then a else b)*oneStep a b H s) s := by
  rcases hs.lt_or_gt with h|h
  · have he : oneStep a b H =ᶠ[𝓝 s] fun t => exp (a*t) := by
      filter_upwards [gt_mem_nhds h] with t ht
      exact if_pos ht.le
    rw [he.eq_of_nhds,if_pos h.le]
    exact (scalar a s).congr_of_eventuallyEq he
  have he : oneStep a b H =ᶠ[𝓝 s] fun t => exp (a*H+b*(t-H)) := by
    filter_upwards [lt_mem_nhds h] with t ht
    exact if_neg (not_le.mpr ht)
  rw [he.eq_of_nhds,if_neg (not_le.mpr h)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  simpa only [mul_one,mul_comm b (exp _)] using
    ((((hasDerivAt_id' s).sub_const H).const_mul b).const_add (a*H)).exp

theorem diagTurn (m h H : ℝ) :
    tri m (-h) 0 0 H * tri m h 0 0 H = exp (2*m*H) • (1:M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,tri,←exp_add] <;>
    ring

def weightStep (a b H β x s : ℝ) := ∫ t in (0:ℝ)..s, β*x*oneStep a b H t
theorem partialStep (a b H β x s : ℝ) :
    HasDerivAt (weightStep a b H β x) (β*x*oneStep a b H s) s := by
  have hc := continuous_const (y := β*x) |>.mul (continuousStep a b H)
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
theorem stepCost (a b H : ℝ) (hb : 0 < β) (hx : 0 < x) (hs : 0 < s) :
    0 < weightStep a b H β x s := by
  have hc := continuous_const (y := β*x) |>.mul (continuousStep a b H)
  exact intervalIntegral.integral_pos hs hc.continuousOn
    (fun t _ => (mul_pos (mul_pos hb hx) (positiveStep a b H t)).le)
    ⟨0,left_mem_Icc.mpr hs.le,mul_pos (mul_pos hb hx) (positiveStep a b H 0)⟩

end RenewableSelfRevision.PeriodAudit
