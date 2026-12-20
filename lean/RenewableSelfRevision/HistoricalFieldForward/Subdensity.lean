import RenewableSelfRevision.HistoricalFieldForward.Smoothing

/-! Lebesgue density for the projected modes at every positive time,
conditionally on any specified material class without normalizing its mass. -/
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

def law (x : E) (i : I) (t : ℝ) :=
  ((C.kernel G b m c t x).restrict {z | z.1 = i}).map (fun z => z.2.2)

instance finite (x : E) (i : I) (t : ℝ) : IsFiniteMeasure (law C G b m c x i t) := by
  unfold law
  infer_instance

theorem ac (x : E) (i : I) {t : ℝ} (ht : 0 < t) :
    law C G b m c x i t ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk (fun A hm ha => ?_)
  have hz : Tendsto (fun u => ENNReal.ofReal ((M).B*u)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun u => ENNReal.ofReal ((M).B*u)) := ENNReal.continuous_ofReal.comp
      (continuous_const.mul continuous_id)
    simpa using hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  refine le_zero_iff.mp (ge_of_tendsto hz ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with u hu hu'
  have hu₀ : 0 < u := hu
  have he : C.kernel G b m c t =
      C.kernel G b m c u ∘ₖ C.kernel G b m c (t-u) := by
    rw [← C.compose G b m c (sub_nonneg.mpr (le_of_lt hu')) hu₀.le,add_sub_cancel]
  have hh : Measurable (fun z : E => z.2.2) := measurable_snd.comp measurable_snd
  rw [law,Measure.map_apply hh hm]
  refine (Measure.restrict_le_self _).trans ?_
  rw [he,Kernel.comp_apply' _ _ _ (hh hm)]
  refine (lintegral_mono (fun y => small_null C G b m c y hu₀ hm ha)).trans ?_
  simp

def q (x : E) (i : I) (t : ℝ) := (law C G b m c x i t).rnDeriv volume

theorem density (x : E) (i : I) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (q C G b m c x i t) = law C G b m c x i t :=
  Measure.withDensity_rnDeriv_eq _ _ (ac C G b m c x i ht)

theorem real_density (x : E) (i : I) {t : ℝ} (ht : 0 < t)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    (∫ y in {y : E | y.1 = i}, f y.2.2 ∂C.kernel G b m c t x) =
      ∫ z, (q C G b m c x i t z).toReal * f z := by
  have hm : Measurable (fun z : E => z.2.2) := measurable_snd.comp measurable_snd
  have he := integral_map (μ:=(C.kernel G b m c t x).restrict {y | y.1=i})
    hm.aemeasurable hf.aestronglyMeasurable
  refine he.symm.trans ?_
  change (∫ z, f z ∂law C G b m c x i t) = _
  conv_lhs => rw [← density C G b m c x i ht]
  exact integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _) _

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
