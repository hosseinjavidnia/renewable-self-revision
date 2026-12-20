import RenewableSelfRevision.HistoricalFieldPaths.Memory

/-! The recording system is a switching system with the same splice law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace System
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E]
    (S : System D E)
open Tape

def recorded : Switch D (Memory E) where
  move := S.write
  jump := (Kernel.id ∥ₖ S.base.jump) ∥ₖ Kernel.id
  rate x := S.base.rate x.1.2
  B := S.base.B
  motion := S.write_meas
  hr := S.base.hr.comp (measurable_snd.comp measurable_fst)
  start := S.write_start
  restart := S.write_comp
  hc _ _ _ := S.base.hc _ _ _
  bound _ := S.base.bound _
  prob := inferInstance

theorem jump_test (x : Memory E) {f : Memory E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.recorded.jump x) =
    ∫⁻ z, f ((x.1.1,z),x.2) ∂S.base.jump x.1.2 := by
  change (∫⁻ y, f y ∂((Kernel.id ∥ₖ S.base.jump) ∥ₖ Kernel.id) x) = _
  rw [Kernel.lintegral_parallelComp _ hf,Kernel.id_apply]
  have he (y : ℝ × E) : (∫⁻ p, f (y,p) ∂Measure.dirac x.2) = f (y,x.2) :=
    lintegral_dirac' _ (show Measurable (fun p => f (y,p))
      from hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  have hm : Measurable (fun z => f (z,x.2)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  rw [Kernel.lintegral_parallelComp _ hm,Kernel.lintegral_id]

theorem coincidence {v w : D} {s a t : ℝ} (h : S.base.Coincide v w s a t) :
    S.recorded.Coincide v w s a t := by
  intro u r x hu hr ht
  change S.write v (u+s) (r+s) x = S.write w u r x
  apply Prod.ext
  · simp [write,h _ _ _ hu hr ht]
  apply Subtype.ext
  funext y
  simp only [write,record,add_sub_add_right_eq_sub]
  by_cases hy : x.1.1 ≤ y ∧ y < x.1.1+(r-u)
  · rw [if_pos hy,if_pos hy,← add_assoc,
      h _ _ _ hu (by linarith [hy.1]) (by linarith [hy.2])]
  rw [if_neg hy,if_neg hy]

def splice {μ : Measure D} {s : ℝ} (J : S.base.Splice μ s) :
    S.recorded.Splice μ s where
  combine := J.combine
  law := J.law
  past w v := S.coincidence (J.past w v)
  future w v t := S.coincidence (J.future w v t)

theorem compose {μ : Measure D} [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (J : S.base.Splice μ s) :
    S.recorded.P μ (t+s) = S.recorded.P μ t ∘ₖ S.recorded.P μ s :=
  S.recorded.physical μ hs ht (S.splice J)

end System

end RenewableSelfRevision.HistoricalFieldPaths
