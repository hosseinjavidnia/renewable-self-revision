import RenewableSelfRevision.Reversal.Coboundary
import RenewableSelfRevision.Reversal.Direction

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (J : S → A → ℝ) (o : S)

/-- The hand calculation with the destination potential gives exactly
the long-run variance, without an aperiodicity or mixing assumption. -/
theorem poisson :
    covariance J J o Q =
      Q.mean o (Q.row (fun i a => (J i a - mean J o Q)^2 +
        2*(J i a-mean J o Q)*solution J o Q (Q.dest i a))) := by
  let G := fun i a => (J i a - mean J o Q)^2 +
    2*(J i a-mean J o Q)*solution J o Q (Q.dest i a)
  let D := innovation J o Q
  let u := solution J o Q
  let f := fun i => u i ^ 2
  have he (i : S) (a : A) :
      D i a*D i a = G i a + f (Q.dest i a) - f i - 2*u i*D i a := by
    unfold G D f u innovation
    ring
  have hr : Q.row (fun i a => D i a * D i a) = Q.row G + Q.avg f - f := by
    funext i
    have hh : ∑ a, Q.p i a * D i a = 0 := congrFun (innovation_row J o Q) i
    have hv (a : A) : Q.p i a * (2*u i*D i a) = 2*u i*(Q.p i a*D i a) := by ring
    simp only [row,smul_eq_mul,he,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
      hv,← mul_sum,hh,mul_zero,sub_zero,← sum_mul,Q.total,one_mul,Pi.add_apply,Pi.sub_apply]
    rfl
  change Q.mean o (Q.row (fun i a => D i a * D i a)) = Q.mean o (Q.row G)
  rw [hr,map_sub,map_add,Q.invariant,add_sub_cancel_right]

theorem curvature [Nonempty S] (M : Block S A) :
    deriv (deriv (M.pressure J)) 0 = covariance J J o M.eigen.law ∧
    Tendsto (fun n : ℕ => finiteCov J J o M.eigen.law n / n) atTop
      (𝓝 (deriv (deriv (M.pressure J)) 0)) := by
  have he := (pressure_curvature M J o 0).deriv
  rw [tilt_zero] at he
  rw [he]
  exact ⟨rfl,covariance_limit _ _ _ _⟩

end RenewableSelfRevision.Reversal
