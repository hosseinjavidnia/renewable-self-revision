import RenewableSelfRevision.Order.StationaryLag
import RenewableSelfRevision.Markov.Driver

/-! The covariance entry used in the coefficient formula is the limiting
per-time covariance of projected uncorrected histories. -/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law Finset Filter Topology
open scoped Classical

variable {S A E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (g h : E →L[ℝ] ℝ)

def projection (Y : S → A → E) (g : E →L[ℝ] ℝ) (i : S) (a : A) := g (Y i a)

theorem projection_center :
    Q.center o (Q.row (projection Y g)) = g (Q.center o (Q.row Y)) := by
  simp only [projection,center,row,map_sum,map_smul]

theorem projection_correct (i : S) (a : A) :
    Q.correct o (projection Y g) i a = g (Q.correct o Y i a) := by
  simp only [projection,correct,corrector,liftSolve,center,row,map_add,map_sub,map_sum,map_smul]

variable [CompleteSpace E]

theorem projection_cross :
    cross Q o (Q.correct o (projection Y g)) (Q.correct o (projection Y h)) =
      h (Q.scatter o (Q.correct o Y) (dir g)) := by
  simp only [cross,mean_weight,projection_correct,scatter,LinearMap.coe_mk,
    AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,dir_eval]

theorem projected_limit (hy : Q.center o (Q.row Y) = 0) :
    Tendsto (fun n : ℕ =>
      Q.mean o (pathCross Q (projection Y g) (projection Y h) n) / (n:ℝ))
      atTop (𝓝 (h (Q.scatter o (Q.correct o Y) (dir g)))) := by
  rw [← projection_cross]
  exact pathCross_limit Q o _ _ (by rw [projection_center,hy,map_zero])
    (by rw [projection_center,hy,map_zero])

end RenewableSelfRevision.Order
