import RenewableSelfRevision.EntranceAudit.Balance
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Face
def solution (x t : ℝ) := (Real.sqrt x + t/2)^2

theorem flow {x s : ℝ} (t : ℝ) (hs : 0 ≤ s) :
    solution (solution x s) t = solution x (s+t) := by
  unfold solution
  rw [Real.sqrt_sq (by positivity)]
  ring

theorem start {x : ℝ} (hx : 0 ≤ x) : solution x 0 = x := by
  simp [solution,Real.sq_sqrt hx]

theorem derivative (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (solution x) (Real.sqrt (solution x t)) t := by
  unfold solution
  rw [Real.sqrt_sq (by positivity)]
  convert (((hasDerivAt_id' t).div_const 2).const_add (Real.sqrt x)).pow 2 using 1
  norm_num
  ring

theorem leaves {t : ℝ} (ht : 0 < t) :
    HasDerivAt (solution 0) 0 0 ∧ 0 < solution 0 t := by
  refine ⟨?_,by unfold solution;positivity⟩
  simpa [start le_rfl] using derivative 0 (le_refl 0)

theorem stays (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0:ℝ)) (Real.sqrt 0) t := by
  simpa using hasDerivAt_const t (0:ℝ)
end Face
end RenewableSelfRevision.EntranceAudit
