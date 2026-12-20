import RenewableSelfRevision.HistoricalFieldForward.Causal

/-! Right derivative at arbitrary times for a frozen law with integrable
small-time slopes. No generator assertion for the coupled law is assumed. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

theorem right {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (h : Tendsto (fun u : ℝ => u⁻¹ • (f (t+u) - f t)) (𝓝[>] 0) (𝓝 d)) :
    HasDerivWithinAt f d (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  have hu : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h₀ : Tendsto id (𝓝[>] t) (𝓝 t) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h₀.sub_const t
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (show t < s from hs)
  simpa only [Function.comp_def,add_sub_cancel,← slope_def_module] using h.comp hu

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

theorem change (x : E) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {f : E → ℂ} (hf : Test f) :
    u⁻¹ • (mean C G b m c f (t+u) x - mean C G b m c f t x) =
      ∫ y, u⁻¹ • (mean C G b m c f u y - f y) ∂C.kernel G b m c t x := by
  have he := hf.apply (C.kernel G b m c u)
  unfold mean
  rw [add_comm t u,C.compose G b m c ht hu,Kernel.integral_comp
    (hf.int ((C.kernel G b m c u ∘ₖ C.kernel G b m c t) x)),
    integral_smul,integral_sub (he.int _) (hf.int _)]

theorem generator (x : E) {t : ℝ} (ht : 0 ≤ t) {f : E → ℂ}
    (hf : Test f) (hcf : Continuous f) {d : E → ℂ}
    (hd : ∀ y, Tendsto (fun u : ℝ => u⁻¹ • (frozenTest C G b m c f u y-f y))
      (𝓝[>] 0) (𝓝 (d y)))
    {B : E → ℝ} (hi : Integrable B (C.kernel G b m c t x))
    (hb : ∀ u : ℝ, 0 < u → ∀ y,
      ‖u⁻¹ • (frozenTest C G b m c f u y-f y)‖ ≤ B y) :
    HasDerivWithinAt (fun v => mean C G b m c f v x)
      (∫ y, source C G f y + d y ∂C.kernel G b m c t x) (Ici t) t := by
  let F (u : ℝ) (y : E) := u⁻¹ • (mean C G b m c f u y - f y)
  have he (u) (y) : F u y =
      u⁻¹ • (mean C G b m c f u y - frozenTest C G b m c f u y) +
      u⁻¹ • (frozenTest C G b m c f u y - f y) := by
    rw [← smul_add,sub_add_sub_cancel]
  have h : Tendsto (fun u => ∫ y, F u y ∂C.kernel G b m c t x) (𝓝[>] 0)
      (𝓝 (∫ y, source C G f y + d y ∂C.kernel G b m c t x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 2*(M).B + B y)
      (Eventually.of_forall fun u => ?_) ?_ ((integrable_const _).add hi) ?_
    · exact (show Measurable (F u) from measurable_const.smul
        ((hf.apply (C.kernel G b m c u)).1.sub hf.1)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u hu
      refine Eventually.of_forall fun y => ?_
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (residual_bound C G b m c y hu hf) (hb u hu y))
    refine Eventually.of_forall fun y => ?_
    simp_rw [he]
    exact (causal C G b m c y hf hcf).add (hd y)
  apply right
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (change C G b m c x ht (le_of_lt hu) hf).symm

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
