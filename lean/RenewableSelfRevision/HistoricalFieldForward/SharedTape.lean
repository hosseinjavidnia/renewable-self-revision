import RenewableSelfRevision.HistoricalFieldForward.Embedding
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

def record (x : Memory E) : Memory F :=
  ((x.1.1,e x.1.2),⟨fun u => e (x.2.1 u),fun t => hc.continuousAt.comp_continuousWithinAt (x.2.2 t)⟩)

include h in
theorem lift : Shares S.recorded V.recorded (record e hc) := by
  have hm : Measurable (record e hc) := by
    refine ((measurable_fst.comp measurable_fst).prodMk
      (h.meas.comp (measurable_snd.comp measurable_fst))).prodMk ?_
    exact Measurable.subtype_mk (measurable_pi_iff.mpr fun u =>
      h.meas.comp ((Tape.eval u).comp measurable_snd))
  refine ⟨hm,?_,fun _ => h.rate _,?_⟩
  · intro w s t x
    change V.write w s t (record e hc x) = record e hc (S.write w s t x)
    apply Prod.ext
    · simp [HistoricalFieldPaths.System.write,record,h.motion]
    apply Subtype.ext
    funext u
    simp only [HistoricalFieldPaths.System.write,record,Tape.record,h.motion]
    split <;> rfl
  intro x f hf
  have hh : Measurable (fun y => f (record e hc y)) := hf.comp hm
  rw [V.jump_test _ hf,S.jump_test _ hh]
  exact h.mark x.1.2 (f:=fun y => f ((x.1.1,y),(record e hc x).2))
    (hf.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))

variable (μ : Measure D) [IsProbabilityMeasure μ] [T2Space E] [T2Space F]
    [SecondCountableTopology E] [SecondCountableTopology F] [BorelSpace E] [BorelSpace F]
    (A : ∀ s, 0 ≤ s → S.base.Splice μ s) (B : ∀ s, 0 ≤ s → V.base.Splice μ s)
include h hc A B
open Sample

theorem history (x : E) {t : ℝ} (ht : 0 ≤ t) {f : (ℝ → F) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f (past t z) ∂V.law μ (e x)) = ∫⁻ z, f (e ∘ past t z) ∂S.law μ x := by
  have hg : Measurable (fun p : ℝ → E => f (e ∘ p)) :=
    hf.comp (measurable_pi_iff.mpr (fun _ => h.meas.comp (measurable_pi_apply _)))
  rw [V.history μ B _ ht hf,S.history μ A _ ht hg]
  refine Eq.trans (physical S.recorded V.recorded _ (lift S V e hc h) μ
    (f:=fun y => f (saved t y)) (hf.comp (saved_meas t)) t (Tape.blank x)) ?_
  refine lintegral_congr_ae (Eventually.of_forall fun y => congrArg f ?_)
  funext u
  simp only [saved,record,Function.comp_apply,Tape.read]
  split <;> rfl

end Identify

end RenewableSelfRevision.HistoricalFieldForward
