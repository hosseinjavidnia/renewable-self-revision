import RenewableSelfRevision.HistoricalFamilyAudit.Resolvent

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics HistoricalTransitionAudit Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S : Type} [Fintype S] [Nonempty S] {G : Matrix S S ℝ} {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- D j is the set of history-time pairs alive in state j.
Its sections are empty beyond the parent's lifetime.
Tonelli identifies the expected integral up to death. -/
theorem occupied (hk : Killed G) (hT : 0 < T) (ht : ‖flow G T‖ < 1)
    (v : S → ℝ) (hv : ∀ j,0 ≤ v j) (i : S)
    (D : S → Set (Ω × ℝ)) (hD : ∀ j, MeasurableSet (D j))
    (law : ∀ j, ∀ t : ℝ, 0 < t → μ.real {ω | (ω,t) ∈ D j} = flow G t i j) :
    (∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ), ∑ j,(D j).indicator
      (fun _ => ENNReal.ofReal (v j)) (ω,t) ∂volume ∂μ) =
      ENNReal.ofReal (((-G)⁻¹ *ᵥ v) i) := by
  let f (j : S) := (D j).indicator (fun _ => ENNReal.ofReal (v j))
  have hm (j : S) : Measurable (f j) := measurable_const.indicator (hD j)
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  have he := Flux.exhaust hT ((Flux.row v i).continuous.comp hc)
    (fun t h => Flux.sign hk hv i t h) (occupancy hT ht v i)
  rw [← he,lintegral_lintegral_swap (f:=fun ω t => ∑ j, f j (ω,t))
    (Measurable.aemeasurable (Finset.measurable_sum _ fun j _ => hm j))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
  have ht' : 0 < t := h
  change (∫⁻ ω,∑ j, f j (ω,t) ∂μ) = ENNReal.ofReal (∑ j,flow G t i j * v j)
  rw [lintegral_finset_sum univ (f:=fun j ω => f j (ω,t))
      (fun j _ => (hm j).comp (measurable_id.prodMk measurable_const)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg ((hk.subkernel ht'.le).nn i j) (hv j))]
  apply Finset.sum_congr rfl
  intro j _
  have hs : MeasurableSet {ω | (ω,t) ∈ D j} :=
    (hD j).preimage (measurable_id.prodMk measurable_const)
  change (∫⁻ ω,{ω | (ω,t) ∈ D j}.indicator (fun _ => ENNReal.ofReal (v j)) ω ∂μ) = _
  rw [lintegral_indicator hs,lintegral_const, Measure.restrict_apply_univ, ← law j t ht',
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,mul_comm]

end RenewableSelfRevision.HistoricalFamilyAudit.Resolvent
