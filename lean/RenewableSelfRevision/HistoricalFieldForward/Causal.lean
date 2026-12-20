import RenewableSelfRevision.HistoricalFieldForward.Physical

/-! The derivative contribution from the actual jump law, before adding
the field derivative on a phase held fixed. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Reaction
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)

def slope (f : E → ℂ) (t : ℝ) (x : E) (w : ι → Path) :=
  t⁻¹ • (eval C G b m c f t ((0,w),x) - f ((L).advance ((0,w),x) t).2)

theorem slope_bound (x : E) {t : ℝ} (ht : 0 < t) {f : E → ℂ}
    (hf : Test f) (w : ι → Path) :
    ‖slope C G b m c f t x w‖ ≤ 2*(M).B := by
  have he : ‖eval C G b m c f t ((0,w),x) - f ((L).advance ((0,w),x) t).2‖ ≤
      2*((M).B*(t-0)) := Hold.bound L ((0,w),x) ht.le (lift_test hf)
  rw [slope,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_left he (inv_pos.mpr ht).le).trans_eq (by field_simp;ring)

theorem residual_bound (x : E) {t : ℝ} (ht : 0 < t) {f : E → ℂ} (hf : Test f) :
    ‖t⁻¹ • (mean C G b m c f t x - frozenTest C G b m c f t x)‖ ≤ 2*(M).B := by
  rw [(remainder C G b m c x t hf).2]
  simpa only [measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=Noise.law ι)
      (Eventually.of_forall (slope_bound C G b m c x ht hf))

theorem causal (x : E) {f : E → ℂ} (hf : Test f) (hc : Continuous f) :
    Tendsto (fun t : ℝ => t⁻¹ •
      (mean C G b m c f t x - frozenTest C G b m c f t x))
      (𝓝[>] 0) (𝓝 (source C G f x)) := by
  have hm (t) : Measurable (slope C G b m c f t x) := measurable_const.smul
    (((remainder C G b m c x t hf).1.1).sub (free_test C G b m c x t hf).1)
  have he : Tendsto (fun t => ∫ w, slope C G b m c f t x w ∂Noise.law ι)
      (𝓝[>] 0) (𝓝 (∫ _ : ι → Path, source C G f x ∂Noise.law ι)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(M).B)
      (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall (slope_bound C G b m c x ht hf)
    exact Eventually.of_forall fun w => frozen C G b m c ((0,w),x) rfl hf hc
  rw [integral_const,measureReal_univ_eq_one,one_smul] at he
  exact he.congr (fun t => (remainder C G b m c x t hf).2.symm)

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
