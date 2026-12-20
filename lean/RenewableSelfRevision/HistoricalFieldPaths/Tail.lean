import RenewableSelfRevision.HistoricalFieldPaths.Restart

/-! Transfer from every deterministic mature state to the actual random
state at a successful entrance, for any measurable property of the future. -/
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

theorem measurable_law : Measurable (S.law μ) := by
  let K := S.recorded.P μ 1
  have hm : Measurable (fun x : E => (fun _ : Finset.Iic 0 => Tape.blank x)) :=
    measurable_pi_iff.mpr (fun _ => Tape.blank_meas)
  exact (Kernel.traj (X:=fun _ => Memory E) (Chain.step K) 0).measurable.comp hm

end System

namespace Future
open Sample HistoricalFieldClosure.Stopping
open scoped NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
variable {τ : Ω E → ℝ} {A : Set (Ω E)}

variable [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]

omit [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] in
theorem known (ha : AtTime (filtration E) τ A) : MeasurableSet A := by
  have he : A = ⋃ n : ℕ, A ∩ {z | τ z ≤ (n:ℝ)} := by
    ext z
    simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
    exact ⟨fun h => ⟨⌈τ z⌉₊,h,Nat.le_ceil _⟩,fun ⟨_,h,_⟩ => h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (filtration E).le _ _ (ha _ (Nat.cast_nonneg n))

variable (ν : E → Measure (Ω E)) (P : ℝ → Kernel E E)
    (H : Single ν P)
include H

variable [∀ x, IsProbabilityMeasure (ν x)]
    (hi : ∀ x, ∀ᵐ z ∂ν x, X z 0 = x)
include hi

theorem transfer (hm : Measurable ν) (x : E) (ht : Measurable τ) (hp : ∀ z, 0 ≤ τ z)
    (ha : AtTime (filtration E) τ A) {M : Set E} (he : ∀ z ∈ A, X z (τ z) ∈ M)
    {B : Set (ℝ≥0 → E)} (hB : MeasurableSet B)
    (hb : ∀ y ∈ M, ∀ᵐ z ∂ν y, path 0 z ∈ B) :
    ∀ᵐ z ∂(ν x).restrict A, path τ z ∈ B := by
  have hm' : Measurable (fun z => ν (X z (τ z))) :=
    hm.comp (sample_meas.comp (measurable_id.prodMk ht))
  have h₀ : Measurable (path (E:=E) 0) := path_meas measurable_const
  rw [← ae_map_iff (path_meas ht).aemeasurable (p:=fun p => p ∈ B) hB,
    restart ν P H hi hm x ht hp ha,ae_map_iff h₀.aemeasurable (p:=fun p => p ∈ B) hB,ae_iff,
    Measure.bind_apply (s:={z | path 0 z ∉ B}) (h₀ hB.compl) hm'.aemeasurable]
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero_fun
  filter_upwards [ae_restrict_mem (known ha)] with z hz
  exact ae_iff.mp (hb _ (he _ hz))

end Future

end RenewableSelfRevision.HistoricalFieldPaths
