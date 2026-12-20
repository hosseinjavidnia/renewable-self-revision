import RenewableSelfRevision.HistoricalFieldForward.Reaction

/-! Initial derivative of the jump contribution, with the whole driver fixed.
This argument permits drift changes immediately after the first jump. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Abstract
variable {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] (L : Interlace Y)
theorem survival (h : L.Regular) (x : Y) (hx : L.now x = 0)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun u => L.R x (r u)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (L.R x) := (L.regular_R h).comp
    (f:=fun s => (x,s)) (continuous_const.prodMk continuous_id)
  have he : L.R x 0 = 1 := by simp [Interlace.R,hx]
  rw [← he]
  exact hc.continuousAt.tendsto.comp hr
end Abstract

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

theorem measurable_change (x : H) (t : ℝ) {f : E → ℂ} (hf : Test f) :
    Measurable (changeAlong C G b m c f x t) := by
  have he : Test (eval C G b m c f t) := (lift_test hf).apply ((L).total t)
  have hz : Measurable ((L).advance x) := (L).ha.comp (f:=fun s => (x,s))
    (measurable_const.prodMk measurable_id)
  have hr : Measurable ((L).R x) := (L).R_meas.comp (f:=fun s => (x,s))
    (measurable_const.prodMk measurable_id)
  have hw := measurable_fst.comp hz
  have hy := measurable_snd.comp hz
  exact hr.smul ((((M).hm.comp hy).smul
    ((he.1.comp (hw.prodMk ((M).hp.comp hy))).sub measurable_const)).add
      (((M).dm.comp hy).smul ((he.1.comp (hw.prodMk ((M).hd.comp hy))).sub measurable_const)))


theorem limit (x : H) (hx : (L).now x = 0) {f : E → ℂ} (hf : Test f) (hc : Continuous f)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun t => changeAlong C G b m c f x t (t*u)) (𝓝[>] 0)
      (𝓝 (source C G f x.2)) := by
  have hr := C.regular G b m c
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto (fun t => t*u) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const u
  have he : (L).advance x 0 = x := by rw [← hx,(L).start]
  have ha : Continuous ((L).advance x) := hr.flow.comp
    (f:=fun s => (x,s)) (continuous_const.prodMk continuous_id)
  have hz : Tendsto (fun t => (L).advance x (t*u)) (𝓝[>] 0) (𝓝 x) := by
    simpa only [he,Function.comp_def] using ha.continuousAt.tendsto.comp hd
  have hy := continuous_snd.continuousAt.tendsto.comp hz
  have hfree : Tendsto (fun t => f ((L).advance x t).2) (𝓝[>] 0) (𝓝 (f x.2)) := by
    simpa only [he,Function.comp_def,id_eq] using
      (hc.comp (continuous_snd.comp ha)).continuousAt.tendsto.comp ht
  have hstep {a : E → E} (h : Continuous a) :
      Tendsto (fun t => eval C G b m c f t
        (((L).advance x (t*u)).1,a ((L).advance x (t*u)).2) - f ((L).advance x t).2)
        (𝓝[>] 0) (𝓝 (f (a x.2) - f x.2)) := by
    refine Tendsto.sub ?_ hfree
    refine Hold.short L hr (lift_test hf) (hc.comp continuous_snd)
      ((continuous_fst.continuousAt.tendsto.comp hz).prodMk_nhds
        (h.continuousAt.tendsto.comp hy)) ?_ hx
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_le_of_le_one_right (le_of_lt ht) hu.2
  have hp : Continuous (M).progress :=
    ((show Continuous C.go from continuous_of_discreteTopology).comp continuous_fst).prodMk
      continuous_snd
  have hm : Continuous (M).death :=
    ((show Continuous C.loss from continuous_of_discreteTopology).comp continuous_fst).prodMk
      continuous_snd
  have hh : Continuous (M).h := C.h_cont G
  have hw : Continuous (M).d :=
    (show Continuous C.ω from continuous_of_discreteTopology).comp continuous_fst
  have hR := Abstract.survival L hr x hx hd
  have h := hR.smul (((hh.continuousAt.tendsto.comp hy).smul (hstep hp)).add
    ((hw.continuousAt.tendsto.comp hy).smul (hstep hm)))
  rw [one_smul] at h
  exact h

theorem frozen (x : H) (hx : (L).now x = 0) {f : E → ℂ} (hf : Test f) (hc : Continuous f) :
    Tendsto (fun t : ℝ => t⁻¹ • (eval C G b m c f t x - f ((L).advance x t).2))
      (𝓝[>] 0) (𝓝 (source C G f x.2)) := by
  simp_rw [integral C G b m c x _ hf,hx]
  exact average (fun t => measurable_change C G b m c x t hf)
    (fun t s => bound C G b m c x t s hf) (fun _ hu => limit C G b m c x hx hf hc hu)

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
