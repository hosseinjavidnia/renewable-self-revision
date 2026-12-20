import RenewableSelfRevision.Leak.Product

/-! No surviving path with zero penalty is possible outside a fixed
Gaussian null set, uniformly in the initial deficit. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory ProbabilityTheory Real
open scoped NNReal Classical

theorem standard_D : energy D coordinate = 1 :=
  NNReal.eq standard_variance

theorem single_null (r : ℝ) : ∀ᵐ w ∂law D, change 1 w ≠ r := by
  have h := increment_projection D coordinate (show (0:ℝ≥0) ≤ 1 from zero_le_one)
  rw [standard_D,tsub_zero,mul_one] at h
  have hi : ∀ᵐ y ∂gaussianReal 0 1, y ≠ r := by
    letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
    rw [ae_iff]
    simp
  have hm := h.measurePreserving
    (coordinate.continuous.measurable.comp ((eval_measurable 1).sub (eval_measurable 0)))
  have he := hm.quasiMeasurePreserving.ae hi
  simp only [change,toNNReal_one]
  exact he

theorem average_limit {ℓ : ℝ} (hl : 0 < ℓ) (a : ℝ) :
    Tendsto (fun z => average ℓ a z zero_le_one) atTop (𝓝 0) := by
  have he : ∀ᵐ w ∂law D, Tendsto (fun z => best ℓ a z zero_le_one w) atTop (𝓝 0) := by
    filter_upwards [single_null (-(ℓ*(1-a)*1))] with w hw
    by_cases h : (starts ℓ a 1 w).Nonempty
    · obtain ⟨x,hx,he⟩ := best_exact zero_le_one hl.le h
      simp only [he]
      exact tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (penalty_pos one_pos hl hx.1.1 hx.2 hw))
    simp [best,h]
  have hu := tendsto_integral_filter_of_dominated_convergence (μ:=law D)
    (F:=fun z => best ℓ a z zero_le_one) (f:=fun _ => 0) (fun _ => 1)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hz =>
      (best_measurable zero_le_one hl.le hz a).aestronglyMeasurable)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hz => Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (best_nn _ _ _ _ _)]
      exact best_upper zero_le_one hl.le hz a w) (integrable_const _) he
  simpa [average] using hu

end RenewableSelfRevision.Leak
