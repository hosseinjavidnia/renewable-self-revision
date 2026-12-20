import RenewableSelfRevision.HistoricalFieldPaths.Extend

/-! Any measurable terminal test depending on the unaltered prefix and the
current state can be computed with the physical kernel. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace System
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E]
    (S : System D E)
open Tape

theorem sector {x y : Memory E} (w : D) {s t : ℝ} (h : Keeps x y s) (hs : 0 ≤ s)
    (ht : s ≤ t) {f : Memory E → ℝ≥0∞} {g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ v, Keeps x v t → f v = g v.1.2) (n : ℕ) :
    (∫⁻ v, f v.2 ∂S.recorded.run.sector t n ((s,w),y)) =
      ∫⁻ v, g v.2 ∂S.base.run.sector t n ((s,w),y.1.2) := by
  have hf' : Measurable (fun z : Lift D (Memory E) => f z.2) := hf.comp measurable_snd
  have hg' : Measurable (fun z : Lift D E => g z.2) := hg.comp measurable_snd
  induction n generalizing s y with
  | zero =>
    simp only [Interlace.sector,Interlace.iter,Kernel.comp_id]
    rw [Interlace.silent_test _ _ _ hf',Interlace.silent_test _ _ _ hg']
    change _ * f (S.write w s t y) = _ * g (S.write w s t y).1.2
    rw [he _ (S.keeps_write w h hs ht)]
    rfl
  | succ n ih =>
    rw [Interlace.sector_succ,Interlace.sector_succ,
      Kernel.lintegral_comp _ _ _ hf',Kernel.lintegral_comp _ _ _ hg']
    exact S.first w h hs t hf'.lintegral_kernel hg'.lintegral_kernel
      (fun u hu hu' v hv => ih hv (hs.trans hu.le) hu')

theorem conditional (x : Memory E) (w : D) {t : ℝ} (ht : 0 ≤ t)
    {f : Memory E → ℝ≥0∞} {g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ v, Keeps x v t → f v = g v.1.2) :
    (∫⁻ y, f y ∂S.recorded.conditional t (w,x)) =
      ∫⁻ y, g y ∂S.base.conditional t (w,x.1.2) := by
  rw [Switch.conditional_test _ _ _ _ hf,Switch.conditional_test _ _ _ _ hg,
    Interlace.total,Interlace.total,Kernel.sum_apply,Kernel.sum_apply,
    lintegral_sum_measure,lintegral_sum_measure]
  exact tsum_congr fun n => S.sector w (keeps_start x) le_rfl ht hf hg he n

theorem project (μ : Measure D) [IsProbabilityMeasure μ] (x : Memory E) {t : ℝ} (ht : 0 ≤ t)
    {f : Memory E → ℝ≥0∞} {g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ v, Keeps x v t → f v = g v.1.2) :
    (∫⁻ y, f y ∂S.recorded.P μ t x) = ∫⁻ y, g y ∂S.base.P μ t x.1.2 := by
  rw [Switch.P_test _ _ _ _ hf,Switch.P_test _ _ _ _ hg]
  exact lintegral_congr_ae (Eventually.of_forall fun w => S.conditional x w ht hf hg he)

theorem project_event (μ : Measure D) [IsProbabilityMeasure μ] (x : Memory E) {t : ℝ}
    (ht : 0 ≤ t) {A : Set (Memory E)} {B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : ∀ v, Keeps x v t → (v ∈ A ↔ v.1.2 ∈ B)) :
    S.recorded.P μ t x A = S.base.P μ t x.1.2 B := by
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have hg : Measurable (B.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hB
  have e := S.project μ x ht hf hg (fun v hv => by
    by_cases h : v ∈ A
    · simp [h,(he v hv).mp h]
    simp [h,mt (he v hv).mpr h])
  simpa only [lintegral_indicator hA,lintegral_indicator hB,lintegral_const,
    one_mul,Measure.restrict_apply_univ] using e

theorem sure (μ : Measure D) [IsProbabilityMeasure μ] (x : Memory E) {t : ℝ}
    (ht : 0 ≤ t) {Q : Memory E → Prop} (hq : MeasurableSet {v | Q v})
    (he : ∀ v, Keeps x v t → Q v) :
    ∀ᵐ v ∂S.recorded.P μ t x, Q v := by
  rw [ae_iff]
  have hq' : MeasurableSet {v | ¬ Q v} := hq.compl
  rw [S.project_event μ x ht hq' MeasurableSet.empty (fun v hv => by simp [he v hv]),measure_empty]

end System

end RenewableSelfRevision.HistoricalFieldPaths
