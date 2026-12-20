import RenewableSelfRevision.HistoricalFieldPaths.Joint

/-! Construction of a strong Markov path from spliceable drivers and the
nonexplosive finite-horizon law, without a prior assumption of realization. -/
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

open HistoricalFieldAudit

theorem realize [TopologicalSpace.PseudoMetrizableSpace E] (x : E) :
    Realization (S.law μ x) (Sample.filtration E) Sample.X (S.base.P μ) := by
  refine ⟨sample_meas,Eventually.of_forall Sample.right,?_⟩
  intro t u ht hu A hA f hf hp
  have h₀ : Test f := ⟨hf.measurable,hp⟩
  have h₁ : Test (fun ω => f (X ω (t+u))) :=
    ⟨hf.measurable.comp (Sample.at_time _),fun _ => hp _⟩
  have h₂ : Test (fun ω => ∫ y, f y ∂S.base.P μ u (X ω t)) :=
    ⟨(hf.measurable.stronglyMeasurable.integral_kernel
      (κ:=S.base.P μ u)).measurable.comp (Sample.at_time _),fun _ => h₀.bounds _⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun ω => (h₁.2 ω).1))
    (integral_nonneg (fun ω => (h₂.2 ω).1))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (h₁.int _) (Eventually.of_forall fun ω => (h₁.2 ω).1),
    ofReal_integral_eq_lintegral_ofReal (h₂.int _) (Eventually.of_forall fun ω => (h₂.2 ω).1)]
  refine Eq.trans (S.markov μ J x ht hu hA hf.measurable.ennreal_ofReal) ?_
  exact lintegral_congr_ae (Eventually.of_forall fun _ =>
    (ofReal_integral_eq_lintegral_ofReal (h₀.int _)
      (Eventually.of_forall fun y => (hp y).1)).symm)

end System

end RenewableSelfRevision.HistoricalFieldPaths
