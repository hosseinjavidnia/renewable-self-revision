import RenewableSelfRevision.HistoricalFieldPaths.History

/-! Conditional future state given the entire observed past. -/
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
theorem evaluate {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (y : Memory E) (hy : y.1.1 = s)
    {f : (ℝ → E) × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f (saved s v,read v (s+u)) ∂S.recorded.P μ u y) =
      ∫⁻ p, f (saved s y,p) ∂S.base.P μ u (read y s) := by
  have he : read y s = y.1.2 := by simp [Tape.read,hy]
  rw [he]
  refine S.project μ y hu (hf.comp ((saved_meas s).prodMk (read_meas _)))
    (hf.comp (measurable_const.prodMk measurable_id)) ?_
  intro v hv
  have hp : saved s v = saved s y := funext fun a => hv.2 _ (hy.symm ▸ (Sample.range hs a).2)
  simp [Tape.read,hv.1,hy,hp]

theorem joint (x : E) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    {f : (ℝ → E) × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (past s z,X z (s+u)) ∂S.law μ x) =
      ∫⁻ z, ∫⁻ p, f (past s z,p) ∂S.base.P μ u (X z s) ∂S.law μ x := by
  have hm : Measurable (fun p : ℝ → E => (fun a => p (cutoff s a),p (s+u))) :=
    (measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)).prodMk (measurable_pi_apply _)
  have he := S.history μ J x (add_nonneg hs hu) (hf.comp hm)
  simp only [Function.comp_apply,past,saved,clip (le_add_of_nonneg_right hu),
    show cutoff (s+u) (s+u) = s+u by simp [cutoff,max_eq_right (add_nonneg hs hu)]] at he
  have hg : Measurable (fun p : ℝ → E => ∫⁻ w, f (p,w) ∂S.base.P μ u (p s)) :=
    hf.lintegral_kernel_prod_right'
      (κ:=(S.base.P μ u).comap _ (measurable_pi_apply s))
  have hg' := S.history μ J x hs hg
  simp only [past,saved,show cutoff s s = s by simp [cutoff,max_eq_right hs]] at hg'
  refine he.trans (Eq.trans ?_ hg'.symm)
  have hf' : Measurable (fun v => f (saved s v,read v (s+u))) :=
    hf.comp ((saved_meas s).prodMk (read_meas _))
  conv_lhs => arg 1; rw [add_comm s u,S.compose hs hu (J s hs)]
  refine Eq.trans (Kernel.lintegral_comp _ _ _ hf') ?_
  exact lintegral_congr_ae ((S.elapsed μ x hs).mono fun y hy => S.evaluate μ hs hu y hy hf)

theorem markov (x : E) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    {A : Set (ℕ → Memory E)} (hA : MeasurableSet[Sample.filtration E s] A)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in A, g (X z (s+u)) ∂S.law μ x) =
      ∫⁻ z in A, ∫⁻ p, g p ∂S.base.P μ u (X z s) ∂S.law μ x := by
  classical
  rcases Sample.event hA with ⟨B,hB,rfl⟩
  let f (z : (ℝ → E) × E) := if z.1 ∈ B then g z.2 else 0
  have hm : Measurable f := Measurable.ite (measurable_fst hB)
    (hg.comp measurable_snd) measurable_const
  have h := past_meas (E:=E) s hB
  rw [← lintegral_indicator h,← lintegral_indicator h]
  refine Eq.trans ?_ ((S.joint μ J x hs hu hm).trans ?_)
  · exact lintegral_congr_ae (Eventually.of_forall fun z => by
      by_cases hz : past s z ∈ B <;> simp [f,hz])
  exact lintegral_congr_ae (Eventually.of_forall fun z => by
    by_cases hz : past s z ∈ B <;> simp [f,hz])

end System

end RenewableSelfRevision.HistoricalFieldPaths
