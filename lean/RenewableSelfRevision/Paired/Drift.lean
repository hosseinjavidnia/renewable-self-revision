import RenewableSelfRevision.Paired.Law
import RenewableSelfRevision.Joint.Formula

/-! The covariance in the rejected-deposit theorem is a long-run covariance.
In these one-state offer laws the Poisson correction cancels identically.
This identifies the drift of the centered mark with that of the fitted
linear combination of debits, without assuming the desired projection. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Markov Lower
open scoped Classical

-- The general law uses classical equality on its abstract state type.
local instance (priority := high) : DecidableEq Unit :=
  fun i j => Classical.propDecidable (i = j)

abbrev stockMap := ContinuousLinearMap.pi store
abbrev Design.driver (d : Design) := lawMap d.law () d.signal

theorem iid_covariance (d : Design) (g h : Signal →L[ℝ] ℝ) :
    Joint.covariance d.law () d.signal g h =
      d.avg (fun a => g (d.signal () a) * h (d.signal () a)) := by
  have hw : d.law.weight () () = 1 := by simpa using d.law.weight_sum ()
  rw [Joint.covariance_eval, Fintype.sum_unique]
  change d.law.weight () () * _ = _
  rw [hw, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : d.law.correct () d.signal () a = d.signal () a := by
    rw [Law.correct, show d.law.dest () a = () from Subsingleton.elim _ _, add_sub_cancel_right]
  rw [he]

theorem same_resource_drift (r : Rule) :
    stockMap (Wiener.drift (design r).driver revision) =
    stockMap (Wiener.drift (design r).driver (fitted (weights r))) := by
  funext i
  let d := design r
  refine (Joint.drift_eval d.law () d.signal revision (store i)).trans
    (Eq.trans ?_ (Joint.drift_eval d.law () d.signal (fitted (weights r)) (store i)).symm)
  rw [iid_covariance, iid_covariance]
  exact fitted_covariance r i

end RenewableSelfRevision.Paired
