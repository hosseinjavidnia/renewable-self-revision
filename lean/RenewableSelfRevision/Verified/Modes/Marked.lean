import RenewableSelfRevision.Verified.Modes.Input

/-! Independence of the future transformed path from both original histories
and the entire independent auxiliary source, at deterministic cuts. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Noise
variable {O : Type*} [MeasurableSpace O] {P : Measure O} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (M : ι → Mode) {B : O → ι → Path}
    {D : Type*} [MeasurableSpace D] {A : O → D}

theorem input_split (h : Inputs P B) (hA : Measurable A) (hi : IndepFun B A P) (s : ℝ≥0) :
    MeasurePreserving (fun o => ((A o,stop s (B o)),drivers M (future s (B o)))) P
      (((P.map A).prod ((Noise.law ι).map (stop s))).prod (Noise.law ι)) := by
  haveI : IsProbabilityMeasure (P.map A) := ⟨by rw [Measure.map_apply hA .univ]; simp⟩
  haveI : IsProbabilityMeasure ((Noise.law ι).map (stop s)) :=
    ⟨by rw [Measure.map_apply (stop_meas s) .univ]; simp⟩
  have hb := input_law h
  have hab : MeasurePreserving (fun o => (A o,B o)) P ((P.map A).prod (Noise.law ι)) := by
    refine ⟨hA.prodMk hb.measurable,?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hb.measurable.aemeasurable).mp
      hi.symm,hb.map_eq]
  have e := ((MeasurePreserving.id (P.map A)).prod (split (ι:=ι) s)).comp hab
  have f := (measurePreserving_prodAssoc (P.map A) ((Noise.law ι).map (stop s))
    (Noise.law ι)).symm.comp e
  exact ((MeasurePreserving.id _).prod (drivers_law M)).comp f

theorem marked_independence (h : Inputs P B) (hA : Measurable A) (hi : IndepFun B A P)
    (s : ℝ≥0) :
    IndepFun (fun o => (A o,stop s (B o))) (fun o => drivers M (future s (B o))) P := by
  haveI : IsProbabilityMeasure (P.map A) := ⟨by rw [Measure.map_apply hA .univ]; simp⟩
  haveI : IsProbabilityMeasure ((Noise.law ι).map (stop s)) :=
    ⟨by rw [Measure.map_apply (stop_meas s) .univ]; simp⟩
  have he := input_split M h hA hi s
  have left := measurePreserving_fst.comp he
  have right := measurePreserving_snd.comp he
  apply (indepFun_iff_map_prod_eq_prod_map_map left.measurable.aemeasurable
    right.measurable.aemeasurable).mpr
  rw [left.map_eq,right.map_eq]
  exact he.map_eq

omit [Fintype ι] in
theorem causal (w : ι → Path) (s : ℝ≥0) (i : ι) :
    Wiener.stopped ((M i).U s) (drivers M (stop s w) i) =
      Wiener.stopped ((M i).U s) (drivers M w i) := by
  ext t
  have e := driver_stop (M i) (w i) _ (min_le_right t ((M i).U s))
  rw [inv_clock] at e
  exact e

end RenewableSelfRevision.Modes

