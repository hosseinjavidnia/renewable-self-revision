import RenewableSelfRevision.Reversal.Analytic
import RenewableSelfRevision.Reversal.Symmetry

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Perron Perron.Block Sensitivity
open scoped Classical

abbrev Plane := ℝ × ℝ
def direction (g : Plane → ℝ) (s : Plane) := fderiv ℝ g s (0,1)

theorem direction_analytic {g : Plane → ℝ} {x : Plane} (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (direction g) x :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0,1):Plane) :
    (Plane →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt _).comp' hg.fderiv

theorem vertical {g : Plane → ℝ} {x : Plane} (hg : AnalyticAt ℝ g x) :
    HasDerivAt (fun t => g (x.1,t)) (direction g x) x.2 := by
  have he : HasDerivAt (fun t : ℝ => (x.1,t)) (0,1) x.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact hg.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt x.2 he

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
  {P : ℝ → Block S A} (J : S → A → ℝ) (o : S)

theorem first {x : Plane} (hg : AnalyticAt ℝ (pressure P J) x) :
    direction (pressure P J) x = ((P x.1).tilt J x.2).localMean J o :=
  (vertical hg).unique ((P x.1).pressure_regular J o x.2).2

theorem second {x : Plane} (hg : AnalyticAt ℝ (pressure P J) x) :
    direction (direction (pressure P J)) x =
      covariance J J o ((P x.1).tilt J x.2).eigen.law := by
  apply (vertical (direction_analytic hg)).unique
  refine (pressure_curvature (P x.1) J o x.2).congr_of_eventuallyEq ?_
  have he : ContinuousAt (fun t => (x.1,t)) x.2 := by fun_prop
  filter_upwards [he.eventually hg.eventually_analyticAt] with t ht
  exact (vertical ht).deriv.symm

variable {M : Block S A} {a : ℝ} {J}

theorem middle (r : Reciprocal M J a) :
    (M.tilt J (-a/2)).localMean J o = 0 := by
  let t := -a/2
  have he : -a-t = t := by unfold t; ring
  have h := (M.pressure_regular J o t).2
  have h1 := (M.pressure_regular J o (-a-t)).2
  have h2 := h1.comp t ((hasDerivAt_const t (-a)).sub (hasDerivAt_id' t))
  have hs : (M.pressure J) ∘ (fun u => -a-u) = M.pressure J :=
    funext fun u => (r.symmetry u).symm
  rw [hs,he] at h2
  change (M.tilt J t).localMean J o = 0
  linarith [h.unique h2]

end RenewableSelfRevision.Reversal
