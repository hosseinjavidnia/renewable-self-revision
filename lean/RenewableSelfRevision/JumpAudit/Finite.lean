import RenewableSelfRevision.JumpAudit.Basin
import RenewableSelfRevision.Kinetic.Triangle
import RenewableSelfRevision.Counting.Jumps
import RenewableSelfRevision.JointLearning.Path
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open Kinetic Predictor
open scoped Matrix Matrix.Norms.Operator
variable {S : Type*} [Fintype S] {Q : Mat S} {L : ℝ → Mat S} {t : ℝ}

theorem solution (ht : 0 ≤ t) (hi : IntervalIntegrable L volume 0 t)
    (he : ∀ s ∈ Icc 0 t, L s = 1 + ∫ u in (0:ℝ)..s, L u * Q) :
    L t = flow Q t := by
  let R (s : ℝ) := flow Q (t-s)
  have hc : Continuous R :=
    (continuous_iff_continuousAt.mpr (fun s => (forward Q s).continuousAt)).comp
      (continuous_const.sub continuous_id)
  have hr (s : ℝ) (_ : s ∈ Icc 0 t) : R s = 1 + ∫ u in s..t, Q * R u := by
    have hh := intervalIntegral.integral_comp_sub_left (a:=s) (b:=t)
      (fun r => Q * flow Q r) t
    change flow Q (t-s) = 1 + ∫ u in s..t, Q * flow Q (t-u)
    rw [hh,sub_self,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => backward Q x) ((continuous_const.mul
        (continuous_iff_continuousAt.mpr (fun x => (backward Q x).continuousAt))).intervalIntegrable _ _),
      flow_zero]
    abel
  have hh := cancel ht (hi.mul_const Q) ((continuous_const.mul hc).intervalIntegrable _ _)
    he hr
  simp only [mul_assoc,sub_self,intervalIntegral.integral_zero,R,sub_zero] at hh
  exact sub_eq_zero.mp hh

theorem solve (ht : 0 ≤ t) (hi : ∀ s, 0 ≤ s → IntervalIntegrable L volume 0 s)
    (he : ∀ s, 0 ≤ s → ∀ i j, L s i j = (1:Mat S) i j +
      ((∫ u in (0:ℝ)..s, L u) * Q) i j) :
    L t = flow Q t := by
  refine solution ht (hi _ ht) (fun s hs => ?_)
  have hh := ((ContinuousLinearMap.mul ℝ (Mat S)).flip Q).intervalIntegral_comp_comm (hi _ hs.1)
  change (∫ u in (0:ℝ)..s, L u * Q) = (∫ u in (0:ℝ)..s, L u) * Q at hh
  rw [hh]
  ext i j
  exact he s hs.1 i j

end RenewableSelfRevision.JumpAudit
