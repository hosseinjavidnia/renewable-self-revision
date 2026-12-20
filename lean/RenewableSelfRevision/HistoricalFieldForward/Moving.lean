import RenewableSelfRevision.HistoricalFieldForward.Generator

/-! Continuity of a first-event integral when only its terminal horizon moves. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Hold
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

theorem moving (x : H) {f : ℝ → H → ℂ} (hf : ∀ t, Test (f t))
    (hc : ∀ y, Continuous (fun t => f t y)) :
    Continuous (fun t => ∫ y, f t y ∂L.first t x) := by
  let g (t u : ℝ) := (L.R x u * L.intensity x u) • ∫ y, f t y ∂L.mark (L.advance x u)
  have he (t) : (∫ y, f t y ∂L.first t x) = ∫ u, (Ioc (L.now x) t).indicator (g t) u := by
    haveI := finite_first L t x
    rw [integral_indicator measurableSet_Ioc]
    exact first_integral L x t ((hf t).int _)
  have hm (t) : Measurable (g t) :=
    ((L.R_meas.comp (f:=fun u => (x,u)) (measurable_const.prodMk measurable_id)).mul
      (L.intensity_meas.comp (f:=fun u => (x,u)) (measurable_const.prodMk measurable_id))).smul
      (((hf t).apply L.mark).1.comp (L.ha.comp
        (f:=fun u => (x,u)) (measurable_const.prodMk measurable_id)))
  have hb (t u) : ‖g t u‖ ≤ L.B := by
    have h : 0 ≤ L.R x u := (exp_pos _).le
    have hu : L.R x u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (integral_nonneg (fun _ => (L.bound _).1)))
    have hr : 0 ≤ L.intensity x u := (L.bound _).1
    rw [show g t u = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h hr)]
    exact (mul_le_of_le_one_right (mul_nonneg h hr) ((hf t).norm _)).trans
      ((mul_le_of_le_one_left hr hu).trans (L.bound _).2)
  have hg (u) : Continuous (fun t => g t u) := by
    refine continuous_const.smul (continuous_of_dominated (bound:=fun _ => 1)
      (fun t => (hf t).1.aestronglyMeasurable) (fun t => Eventually.of_forall (hf t).2)
      (integrable_const _) (Eventually.of_forall hc))
  rw [funext he]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let B := (Ioc (L.now x) (t+1)).indicator (fun _ => L.B)
  have hi : Integrable B volume := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrable_const _)
  refine continuousAt_of_dominated
    (Eventually.of_forall fun s => ((hm s).indicator measurableSet_Ioc).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with s hs
    refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ Ioc (L.now x) s
    · rw [indicator_of_mem hu,show B u = L.B from indicator_of_mem
        (Ioc_subset_Ioc_right (le_of_lt hs) hu) _]
      exact hb _ _
    rw [indicator_of_notMem hu,norm_zero]
    exact indicator_nonneg (fun _ _ => (L.bound x).1.trans (L.bound x).2) _
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff]
  filter_upwards [hne] with u hu
  by_cases he' : L.now x < u
  · rcases lt_or_gt_of_ne hu with h|h
    · refine (hg u).continuousAt.congr ?_
      filter_upwards [lt_mem_nhds h] with s hs
      exact (indicator_of_mem (show u ∈ Ioc (L.now x) s from ⟨he',le_of_lt hs⟩) _).symm
    refine (continuousAt_const (y:=(0:ℂ))).congr ?_
    filter_upwards [gt_mem_nhds h] with s hs
    exact (indicator_of_notMem (show u ∉ Ioc (L.now x) s from fun h =>
      (not_le.mpr hs) h.2) _).symm
  simp [he']
  exact continuousAt_const

end Hold

end RenewableSelfRevision.HistoricalFieldForward
