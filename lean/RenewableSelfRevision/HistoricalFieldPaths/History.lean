import RenewableSelfRevision.HistoricalFieldPaths.Past

/-! Marginal law of every real-time prefix of the path. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace System
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E]
    (S : System D E)
open Tape

variable (μ : Measure D) [IsProbabilityMeasure μ]

open Sample HistoricalFieldClosure.Stopping
variable [T2Space E] [SecondCountableTopology E] [BorelSpace E]
    (J : ∀ s, 0 ≤ s → S.base.Splice μ s)
include J

omit J [T2Space E] [SecondCountableTopology E] [BorelSpace E] in
theorem elapsed (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂S.recorded.P μ t (blank x), y.1.1 = t :=
  S.sure μ (blank x) ht
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)
    (fun v hv => by simpa [blank] using hv.1)

theorem history (x : E) {t : ℝ} (ht : 0 ≤ t) {f : (ℝ → E) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f (past t z) ∂S.law μ x) =
      ∫⁻ y, f (saved t y) ∂S.recorded.P μ t (blank x) := by
  let n := ⌊t⌋₊+1
  have hn : t < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one t
  have hm := hf.comp (saved_meas t)
  refine Eq.trans ?_ ((S.integer μ J x n hm).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [S.through μ J x ht n hn] with z hz
    exact congrArg f (funext fun u => hz _ (Sample.range ht u))
  have hu := sub_nonneg.mpr hn.le
  rw [← sub_add_cancel (n:ℝ) t,S.compose ht hu (J t ht),Kernel.lintegral_comp _ _ _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [S.elapsed μ x ht] with y hy
  refine Eq.trans (S.project μ y hu hm (measurable_const (a:=f (saved t y))) ?_) ?_
  · intro v hv
    exact congrArg f (funext fun u => hv.2 _ (hy.symm ▸ (Sample.range ht u).2))
  simp

theorem marginal (x : E) {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (X z t) ∂S.law μ x) = ∫⁻ y, f y ∂S.base.P μ t x := by
  have h := S.history μ J x ht (hf.comp (measurable_pi_apply t))
  simp only [Function.comp_apply,past,saved,cutoff,min_self,max_eq_right ht] at h
  refine h.trans (S.project μ (blank x) ht (hf.comp (read_meas t)) hf ?_)
  intro v hv
  have hv' : v.1.1 = t := by simpa [blank] using hv.1
  simp [Tape.read,hv']

theorem initial (x : E) : ∀ᵐ z ∂S.law μ x, X z 0 = x := by
  let A := {y : E | y ≠ x}
  have hm : MeasurableSet A := (measurableSet_singleton x).compl
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hm
  have h := S.marginal μ J x le_rfl hf
  rw [Switch.averaged_zero,lintegral_dirac' _ hf,
    ← lintegral_map hf (Sample.at_time 0),lintegral_indicator hm,lintegral_const,one_mul,
    Measure.restrict_apply_univ,Measure.map_apply (Sample.at_time 0) hm] at h
  rw [ae_iff]
  exact h.trans (indicator_of_notMem (show x ∉ A by simp [A]) _)

end System

end RenewableSelfRevision.HistoricalFieldPaths
