import RenewableSelfRevision.JumpAudit.Finite
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open Kinetic Predictor
open scoped Matrix Matrix.Norms.Operator
variable {S : Type*} [Fintype S] {Q : Mat S} {L : ℝ → Mat S} {t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At each finite restriction, the intensities price the two raw
count records. Departure counts include transfers to excluded states.
Keeping both sides also allows self-events with equal incoming and outgoing counts. -/
structure Flux (S Ω : Type*) [Fintype S] [MeasurableSpace Ω] where
  law : S → Measure Ω
  prob : ∀ i, IsProbabilityMeasure (law i)
  here : ℝ → S → Set Ω
  seen : ∀ t j, MeasurableSet (here t j)
  separate : ∀ t, Pairwise (Function.onFun Disjoint (here t))
  regular : StronglyMeasurable (fun t => (fun i j => (law i).real (here t j) : Mat S))
  rate : Mat S
  total : S → ℝ
  arrive : ℝ → S → S → Ω → ℝ
  leave : ℝ → S → Ω → ℝ
  count : ∀ i j t, 0 ≤ t → ∀ᵐ w ∂law i,
    (here t j).indicator (1:Ω → ℝ) w =
      (1:Mat S) i j + ((∑ k, arrive t k j w) - leave t j w)
  incoming : ∀ i k j t, 0 ≤ t → Integrable (arrive t k j) (law i) ∧
    (∫ w, arrive t k j w ∂law i) =
      (∫ u in (0:ℝ)..t, (law i).real (here u k)) * rate k j
  outgoing : ∀ i j t, 0 ≤ t → Integrable (leave t j) (law i) ∧
    (∫ w, leave t j w ∂law i) =
      (∫ u in (0:ℝ)..t, (law i).real (here u j)) * total j

namespace Flux
attribute [instance] prob
variable (F : Flux S Ω)

def live (t : ℝ) : Mat S := fun i j => (F.law i).real (F.here t j)

def drift := F.rate - Matrix.diagonal F.total

theorem sub (t : ℝ) : Subkernel (F.live t) := by
  refine ⟨fun _ _ => measureReal_nonneg, fun i => ?_⟩
  have he := measureReal_biUnion_finset (μ:=F.law i) (s:=Finset.univ)
    (fun j _ k _ h => F.separate t h) (fun j _ => F.seen t j)
  exact he.ge.trans measureReal_le_one

theorem int (t : ℝ) : IntervalIntegrable F.live volume 0 t := by
  rw [intervalIntegrable_iff, uIoc]
  exact (Integrable.of_bound F.regular.aestronglyMeasurable 1
    (Eventually.of_forall fun s => (F.sub s).norm))

theorem cell (i j : S) (t : ℝ) :
    (∫ u in (0:ℝ)..t, (F.law i).real (F.here u j)) = (∫ u in (0:ℝ)..t, F.live u) i j :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).intervalIntegral_comp_comm (F.int t)

theorem exact (ht : 0 ≤ t) : F.live t = flow F.drift t := by
  refine solve ht (fun s _ => F.int s) ?_
  intro s hs i j
  have hi := F.incoming i
  have ho := F.outgoing i j s hs
  have hh := integrable_finset_sum Finset.univ (fun k _ => (hi k j s hs).1)
  have hj : Integrable (fun w => (∑ k, F.arrive s k j w) - F.leave s j w) (F.law i) :=
    hh.sub ho.1
  have he := integral_congr_ae (F.count i j s hs)
  rw [integral_indicator_one (F.seen s j),
    integral_add (integrable_const _) hj,integral_const,
    integral_sub hh ho.1,integral_finset_sum _ (fun k _ => (hi k j s hs).1), ho.2] at he
  have hp (k) := (hi k j s hs).2
  simp [hp,F.cell] at he
  rw [drift,Matrix.mul_sub,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.mul_apply]
  exact he

end Flux
end RenewableSelfRevision.JumpAudit
