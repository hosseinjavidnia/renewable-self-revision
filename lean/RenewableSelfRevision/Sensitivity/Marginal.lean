import RenewableSelfRevision.Sensitivity.Response
import RenewableSelfRevision.Sensitivity.Covariance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (M : Block S A)
  (J W : S → A → ℝ) (o : S) (t : ℝ)

def response (s : ℝ) := (M.tilt J s).localMean W o

theorem derivative_response : deriv (M.pressure J) = response M J J o :=
  funext fun s => (M.pressure_regular J o s).2.deriv

theorem signed_feed (f : ℝ) :
    (M.tilt J t).localMean (fun i a => W i a - f) o = response M J W o t - f := by
  let Q := (M.tilt J t).eigen.law
  have he : Q.row (fun i a => W i a - f) = Q.row W - (fun _ => f) := by
    funext i
    simp [row,mul_sub,sum_sub_distrib,← sum_mul,Q.total]
  change Q.mean o (Q.row _) = Q.mean o (Q.row W) - f
  rw [he,map_sub,Q.mean_constant]

theorem feed_iff (f : ℝ) :
    (M.tilt J t).localMean (fun i a => W i a - f) o ≤ 0 ↔ response M J W o t ≤ f := by
  rw [signed_feed,sub_nonpos]

def current (s : ℝ) := deriv (M.pressure J) s

theorem current_eq : current M J t = response M J J o t :=
  congrFun (derivative_response M J o) t

theorem selector (hv : 0 < deriv (current M J) t) :
    ∃ p : ℝ → ℝ, p (current M J t) = t ∧
      (∀ᶠ s in 𝓝 t, p (current M J s) = s) ∧
      (∀ᶠ r in 𝓝 (current M J t), current M J (p r) = r) ∧
      HasDerivAt p (deriv (current M J) t)⁻¹ (current M J t) := by
  obtain ⟨i⟩ := ‹Nonempty S›
  have ha : AnalyticAt ℝ (current M J) t := (M.pressure_regular J i t).1.deriv
  have hs : HasStrictDerivAt (current M J) (deriv (current M J) t) t :=
    ha.hasStrictFDerivAt.hasStrictDerivAt
  have hh := hs.hasStrictFDerivAt_equiv hv.ne'
  exact ⟨hs.localInverse _ _ _ hv.ne',hh.localInverse_apply_image,
    hh.eventually_left_inverse,hh.eventually_right_inverse,
    (hs.to_localInverse hv.ne').hasDerivAt⟩

theorem marginal (hv : 0 < deriv (current M J) t) :
    ∃ p : ℝ → ℝ, p (current M J t) = t ∧
      (∀ᶠ s in 𝓝 t, p (current M J s) = s) ∧
      (∀ᶠ r in 𝓝 (current M J t), current M J (p r) = r) ∧
      ∀ W : S → A → ℝ,
      HasDerivAt (response M J W o ∘ p)
        (covariance J W o (M.tilt J t).eigen.law /
          covariance J J o (M.tilt J t).eigen.law) (current M J t) := by
  obtain ⟨p,hp,hl,hr,hd⟩ := selector M J t hv
  refine ⟨p,hp,hl,hr,?_⟩
  intro W
  have h : HasDerivAt (response M J W o) (covariance J W o (M.tilt J t).eigen.law)
      (p (current M J t)) := by
    rw [hp]
    exact response_derivative M J W o t
  have he : deriv (current M J) t = covariance J J o (M.tilt J t).eigen.law :=
    (pressure_curvature M J o t).deriv
  rw [he] at hd
  rw [div_eq_mul_inv]
  exact h.comp _ hd

theorem empirical_marginal (hv : 0 < deriv (current M J) t) :
    Tendsto (fun n : ℕ => (finiteCov J W o (M.tilt J t).eigen.law n / n) /
      (finiteCov J J o (M.tilt J t).eigen.law n / n)) atTop
      (𝓝 (covariance J W o (M.tilt J t).eigen.law /
        covariance J J o (M.tilt J t).eigen.law)) := by
  have he : deriv (current M J) t = covariance J J o (M.tilt J t).eigen.law :=
    (pressure_curvature M J o t).deriv
  rw [he] at hv
  exact (covariance_limit J W o _).div (covariance_limit J J o _) hv.ne'

end RenewableSelfRevision.Sensitivity
