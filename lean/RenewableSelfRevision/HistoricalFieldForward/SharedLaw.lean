import RenewableSelfRevision.HistoricalFieldForward.SharedTape
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Identify
open HistoricalFieldPaths
variable {D E F : Type*} [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
    [TopologicalSpace E] [TopologicalSpace F]
    (S : HistoricalFieldPaths.System D E) (V : HistoricalFieldPaths.System D F)
    (e : E → F) (hc : Continuous e) (h : Shares S.base V.base e)

variable (μ : Measure D) [IsProbabilityMeasure μ] [T2Space E] [T2Space F]
    [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F] [BorelSpace E] [BorelSpace F]
    (A : ∀ s, 0 ≤ s → S.base.Splice μ s) (B : ∀ s, 0 ≤ s → V.base.Splice μ s)
include h hc A B
open Sample Future
open scoped NNReal

theorem path_law (x : E) :
    (V.law μ (e x)).map (path 0) = (S.law μ x).map (fun z => e ∘ path 0 z) := by
  have hp : Measurable (path (E:=F) 0) := path_meas measurable_const
  have he : Measurable (fun z : Future.Ω E => e ∘ path 0 z) :=
    measurable_pi_iff.mpr fun _ => h.meas.comp ((measurable_pi_apply _).comp
      (path_meas measurable_const))
  refine Measure.ext_of_generateFrom_of_iUnion
    (squareCylinders fun _ : ℝ≥0 => {B : Set F | MeasurableSet B}) (fun _ => univ)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ h _ g _ => MeasurableSet.inter h g)
      (fun _ => MeasurableSet.univ)) (iUnion_const univ) ?_ (fun _ => measure_ne_top _ _) ?_
  · exact fun _ => ⟨∅,fun _ => univ,fun _ _ => MeasurableSet.univ,by simp⟩
  rintro _ ⟨s,M,hM,rfl⟩
  let t := s.sup id
  let R := (s : Set ℝ≥0).pi M
  have hm : MeasurableSet R := MeasurableSet.pi s.countable_toSet (fun u _ => hM u (mem_univ _))
  let f (p : ℝ → F) := R.indicator (fun _ => (1:ℝ≥0∞)) (fun u : ℝ≥0 => p u)
  have hf : Measurable f := (measurable_const.indicator hm).comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hu (u : ℝ≥0) (hs : u ∈ s) : cutoff t u = u := by
    have hh : u ≤ t := Finset.le_sup (f:=id) hs
    rw [cutoff,min_eq_left (show (u:ℝ) ≤ t from hh),max_eq_right u.coe_nonneg]
  have hv (p q : ℝ≥0 → F) (hh : ∀ u ∈ s, p u = q u) :
      R.indicator (fun _ => (1:ℝ≥0∞)) p = R.indicator (fun _ => (1:ℝ≥0∞)) q := by
    have h' : p ∈ R ↔ q ∈ R := by
      exact ⟨fun h i hi => (hh i hi) ▸ h i hi,fun h i hi => (hh i hi).symm ▸ h i hi⟩
    by_cases hz : p ∈ R
    · rw [indicator_of_mem hz,indicator_of_mem (h'.mp hz)]
    rw [indicator_of_notMem hz,indicator_of_notMem (mt h'.mpr hz)]
  have hh (z : Future.Ω F) : f (past t z) =
      R.indicator (fun _ => (1:ℝ≥0∞)) (path 0 z) :=
    hv _ _ (fun u h => by simp [past,path,hu u h])
  have hi (z : Future.Ω E) : f (e ∘ past t z) =
      R.indicator (fun _ => (1:ℝ≥0∞)) (e ∘ path 0 z) :=
    hv _ _ (fun u h => by simp [past,path,hu u h])
  have H := history S V e hc h μ A B x t.coe_nonneg hf
  simp_rw [hh,hi] at H
  rw [← lintegral_map (measurable_const.indicator hm) hp,
    ← lintegral_map (measurable_const.indicator hm) he] at H
  simpa only [lintegral_indicator hm,lintegral_const,one_mul,Measure.restrict_apply_univ] using H

end Identify

end RenewableSelfRevision.HistoricalFieldForward
