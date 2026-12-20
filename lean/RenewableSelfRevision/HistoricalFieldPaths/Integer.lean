import RenewableSelfRevision.HistoricalFieldPaths.Pair

/-! Marginal and prefix consistency of the integer-time recording chain. -/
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

def law (x : E) := Chain.full (S.recorded.P μ 1) (blank x)

instance prob (x : E) : IsProbabilityMeasure (S.law μ x) := Chain.prob _ _

theorem integer (J : ∀ s, 0 ≤ s → S.base.Splice μ s) (x : E) (n : ℕ)
    {f : Memory E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (z n) ∂S.law μ x) = ∫⁻ y, f y ∂S.recorded.P μ n (blank x) := by
  induction n generalizing f with
  | zero =>
    rw [law,Chain.initial _ _ hf,Nat.cast_zero,Switch.averaged_zero,lintegral_dirac' _ hf]
  | succ n ih =>
    have hm : Measurable (fun z : Memory E × Memory E => f z.2) := hf.comp measurable_snd
    refine Eq.trans (Chain.pair (S.recorded.P μ 1) (blank x) n hm) ?_
    have hg : Measurable (fun z => ∫⁻ y, f y ∂S.recorded.P μ 1 z) := hf.lintegral_kernel
    refine Eq.trans (ih hg) ?_
    rw [Nat.cast_succ,add_comm (n:ℝ),S.compose (Nat.cast_nonneg n) zero_le_one
      (J n (Nat.cast_nonneg n)),Kernel.lintegral_comp _ _ _ hf]

theorem clock (J : ∀ s, 0 ≤ s → S.base.Splice μ s) (x : E) (n : ℕ) :
    ∀ᵐ z ∂S.law μ x, (z n).1.1 = (n:ℝ) := by
  have hm : MeasurableSet {y : Memory E | y.1.1 = (n:ℝ)} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
  have he := S.sure μ (blank x) (Nat.cast_nonneg n) hm (fun v hv => by
    simpa [blank] using hv.1)
  have heq : (S.law μ x).map (fun z => z n) = S.recorded.P μ n (blank x) := by
    ext A hA
    have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
    have h := S.integer μ J x n hf
    have hm' : Measurable (fun z : ℕ → Memory E => z n) := measurable_pi_apply _
    rw [← lintegral_map hf hm'] at h
    simpa only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ] using h
  rw [← heq] at he
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable he

theorem keeps (x : E) (n : ℕ) (u : ℝ) [T2Space E] [SecondCountableTopology E] [BorelSpace E] :
    ∀ᵐ z ∂S.law μ x, u ≤ (z n).1.1 → Tape.read (z (n+1)) u = Tape.read (z n) u := by
  let A := {p : Memory E × Memory E | u ≤ p.1.1.1 → Tape.read p.2 u = Tape.read p.1 u}
  have hm : MeasurableSet A := by
    simp only [A,imp_iff_not_or]
    have hq : MeasurableSet {p : Memory E × Memory E | Tape.read p.2 u = Tape.read p.1 u} :=
      (((read_meas u).comp measurable_snd).prodMk ((read_meas u).comp measurable_fst))
        isClosed_diagonal.measurableSet
    exact (measurableSet_le measurable_const
      (measurable_fst.comp (measurable_fst.comp measurable_fst))).compl.union
      hq
  refine Chain.pair_ae _ _ n hm fun z => S.sure μ z zero_le_one
    ((measurable_const.prodMk measurable_id) hm) ?_
  exact fun v hv hu => hv.2 u hu

end System

end RenewableSelfRevision.HistoricalFieldPaths
