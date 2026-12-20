import RenewableSelfRevision.Sensitivity.Gradient
import RenewableSelfRevision.Sensitivity.Marginal

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Joint
open scoped Topology
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Block S A) (J : S → A → V) (t u v : V →L[ℝ] ℝ) (o : S)

omit [Fintype S] [Nonempty S] in
theorem shift_price (s : ℝ) :
    biased M J (t+s • u) = (biased M J t).tilt (markPrice J u) s := by
  simp [biased,tilt,markPrice,exp_add,mul_assoc]

theorem directional_mean (W : S → A → ℝ) :
    HasDerivAt (fun s : ℝ => (biased M J (t+s • u)).localMean W o)
      (covariance (markPrice J u) W o (biased M J t).eigen.law) 0 := by
  simp_rw [shift_price]
  exact response_derivative_zero _ _ _ _

variable [FiniteDimensional ℝ V]

theorem gradient_eval (p : V →L[ℝ] ℝ) :
    (fderiv ℝ (logPrice M J) p) v = (biased M J p).localMean (markPrice J v) o := by
  have he : fderiv ℝ (logPrice M J) p = ContinuousLinearMap.apply ℝ ℝ
      ((biased M J p).eigen.law.center o ((biased M J p).eigen.law.row J)) :=
    (price_derivative M J p o).fderiv
  rw [he,projected_mean]
  rfl

theorem hessian :
    (fderiv ℝ (fderiv ℝ (logPrice M J)) t) u v =
      covariance (markPrice J u) (markPrice J v) o (biased M J t).eigen.law := by
  have h := (price_analytic M J t).fderiv.hasStrictFDerivAt.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ => t+s • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add t
  have hh := HasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun s : ℝ => t+s • u)
    (l := fderiv ℝ (logPrice M J)) (by simpa using h :
    HasFDerivAt (fderiv ℝ (logPrice M J)) (fderiv ℝ (fderiv ℝ (logPrice M J)) t)
      (t+(0:ℝ) • u)) hd
  let A' : ((V →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have he := HasFDerivAt.comp_hasDerivAt 0 (f := fderiv ℝ (logPrice M J) ∘ fun s : ℝ => t+s • u)
    A'.hasFDerivAt hh
  apply he.unique
  refine (directional_mean M J t u o (markPrice J v)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => gradient_eval M J v o (t+s • u)

theorem hessian_limit :
    Tendsto (fun n : ℕ => finiteCov (markPrice J u) (markPrice J v) o
      (biased M J t).eigen.law n / n) atTop (𝓝 ((fderiv ℝ (fderiv ℝ (logPrice M J)) t) u v)) := by
  rw [hessian M J t u v o]
  exact covariance_limit _ _ _ _

end RenewableSelfRevision.Sensitivity
