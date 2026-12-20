import RenewableSelfRevision.Learning.Attainment
import RenewableSelfRevision.Learning.Failures
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E C : Set Ω} {b η : ℝ}

theorem marginal_bound (hb : μ.real (E ∩ C) ≤ b) (hη : μ.real Cᶜ ≤ η) :
    μ.real E ≤ min 1 (b+η) := by
  apply le_min measureReal_le_one
  have he : E ⊆ E ∩ C ∪ Cᶜ := by
    intro ω hω
    by_cases h : ω ∈ C
    · exact Or.inl ⟨hω,h⟩
    exact Or.inr h
  exact (measureReal_mono he).trans ((measureReal_union_le _ _).trans (add_le_add hb hη))

omit [IsProbabilityMeasure μ] in
theorem conditional_ratio (hC : MeasurableSet C) :
    (cond μ C).real E = μ.real (E ∩ C) / μ.real C := by
  simp only [measureReal_def, cond_apply hC, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inter_comm C E, div_eq_inv_mul]

theorem conditional_bound (hb : μ.real (E ∩ C) ≤ b) (hC : MeasurableSet C) (hp : 0 < μ.real C) :
    (cond μ C).real E ≤ min 1 (b / μ.real C) := by
  rw [conditional_ratio hC]
  exact le_min ((div_le_one hp).mpr (measureReal_mono inter_subset_right))
    (div_le_div_of_nonneg_right hb hp.le)

/- Exact criterion for retaining the original nominal level after selection. -/
omit [IsProbabilityMeasure μ] in
theorem conditional_level_iff (hC : MeasurableSet C) (hp : 0 < μ.real C) :
    (cond μ C).real E ≤ b ↔ μ.real (E ∩ C) ≤ b * μ.real C := by
  rw [conditional_ratio hC, div_le_iff₀ hp]

theorem two_errors {A R : Set Ω} {bA bR : ℝ} (ha : μ.real (A ∩ C) ≤ bA)
    (hr : μ.real (R ∩ C) ≤ bR) (hη : μ.real Cᶜ ≤ η) :
    μ.real (A ∪ R) ≤ min 1 (bA+bR+η) := by
  apply marginal_bound _ hη
  rw [union_inter_distrib_right]
  exact (measureReal_union_le _ _).trans (add_le_add ha hr)

omit [IsProbabilityMeasure μ] in
theorem conditional_failure (hC : MeasurableSet C) (hp : 0 < μ.real C) (he : C ⊆ E) :
    (cond μ C).real E = 1 := by
  rw [conditional_ratio hC, inter_eq_right.mpr he, div_self hp.ne']

theorem all_positive_radius : radius 0.05 100 < 1 := by
  have h : log (2*100*(100+1)/0.05) < 50 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have he := exp_critical 15 (r := 15) (by norm_num)
    exact lt_trans (show 2*100*(100+1)/0.05 < exp 15 by linarith)
      (exp_lt_exp.mpr (by norm_num))
  apply sqrt_lt' (by norm_num) |>.mpr
  linarith

end RenewableSelfRevision.Learning


