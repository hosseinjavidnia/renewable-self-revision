import RenewableSelfRevision.JumpAudit.Density
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open Kinetic Predictor
open scoped Matrix Matrix.Norms.Operator
variable {S : Type*} [Fintype S] {Q : Mat S} {L : ℝ → Mat S} {t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {τ : Ω → ℝ} {V : Matrix S Unit ℝ}
open Counting

/-- Absorb at the first qualifying hit and discard any other exit.
The set equality is the event recorded on the original histories. -/
structure Restriction (μ : Measure Ω) (A : Set Ω) (τ : Ω → ℝ) (Q : Mat S)
    (V : Matrix S Unit ℝ) (i : S) where
  data : Flux (S ⊕ Unit) Ω
  rate : data.drift = generator Q V
  init : data.law (.inl i) = μ
  take : ∀ t, 0 ≤ t → data.here t (.inr ()) =ᵐ[μ] (A ∩ τ ⁻¹' Iic t : Set Ω)
  allowed : Arrival Q V

def incoming (Q : Mat S) (V : Matrix S Unit ℝ) (i : S) (u : ℝ) := (flow Q u * V) i ()

theorem smooth (Q : Mat S) (V : Matrix S Unit ℝ) (i : S) : Continuous (incoming Q V i) := by
  have hh : Continuous (flow Q) :=
    continuous_iff_continuousAt.mpr fun s => (Predictor.forward Q s).continuousAt
  exact (hh.matrix_mul continuous_const).matrix_elem i ()

namespace Restriction
variable {i : S} (R : Restriction μ A τ Q V i)
include R

theorem deadline (ht : 0 ≤ t) :
    μ.real (A ∩ τ ⁻¹' Iic t) =
      flow (generator Q V) t (.inl i) (.inr ()) := by
  rw [←measureReal_congr (R.take t ht), ← R.rate, ←R.data.exact ht]
  simp [Flux.live,R.init]

theorem formula (ht : 0 ≤ t) :
    μ.real (A ∩ τ ⁻¹' Iic t) = ∫ s in (0:ℝ)..t, incoming Q V i s := by
  have hh : Continuous (flow Q) :=
    continuous_iff_continuousAt.mpr fun s => (Predictor.forward Q s).continuousAt
  rw [R.deadline ht,← upperRight_apply (flow (generator Q V) t),first_return Q V ht]
  exact ((Matrix.entryLinearMap ℝ ℝ i ()).toContinuousLinearMap.intervalIntegral_comp_comm
    ((hh.matrix_mul (continuous_const (y:=V))).intervalIntegrable _ _)).symm

theorem nonnegative (ht : 0 ≤ t) : 0 ≤ incoming Q V i t := by
  have hq : Killed Q := ⟨R.allowed.leave,fun k =>
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => R.allowed.count k j))
      (R.allowed.loss k)⟩
  rw [incoming,Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((hq.subkernel ht).nn _ _) (R.allowed.count _ _)

theorem weighted (ht : Measurable τ) (hp : ∀ w ∈ A, 0 ≤ τ w) :
    (∫⁻ w in A, ENNReal.ofReal (τ w) ∂μ) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * incoming Q V i t) := by
  haveI : IsProbabilityMeasure μ := R.init ▸ R.data.prob (.inl i)
  exact moment ht (smooth _ _ _) (identifies ht hp (smooth _ _ _)
    (fun _ => R.nonnegative) (fun _ => R.formula))
end Restriction
end RenewableSelfRevision.JumpAudit
