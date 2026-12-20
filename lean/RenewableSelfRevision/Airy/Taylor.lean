import RenewableSelfRevision.Airy.Root
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact second-order remainder for signed steps, with evaluation
points inside a fixed compact interval of interpolation parameters. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

structure Test where
  f : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  first : ∀ x, HasDerivAt f (p x) x
  second : ∀ x, HasDerivAt p (q x) x
  smooth : Continuous q

namespace Test
variable (F : Test)

@[fun_prop] theorem continuous : Continuous F.f :=
  continuous_iff_continuousAt.mpr fun x => (F.first x).continuousAt

@[fun_prop] theorem slope_cont : Continuous F.p :=
  continuous_iff_continuousAt.mpr fun x => (F.second x).continuousAt

theorem taylor (x u : ℝ) :
    ∃ c ∈ Icc (0:ℝ) 1,
      F.f (x+u) = F.f x + u*F.p x + u^2/2 * F.q (x+c*u) := by
  let f (t : ℝ) := F.f (x+t*u) + ((1-t)*u)*F.p (x+t*u)
  let g (t : ℝ) := t-t^2/2
  have hf (t : ℝ) : HasDerivAt f ((1-t)*u^2*F.q (x+t*u)) t := by
    have hc : HasDerivAt (fun s => x+s*u) u t := by
      simpa using (((hasDerivAt_id' t).mul_const u).const_add x)
    refine (((F.first _).comp t hc).add
      ((((hasDerivAt_id' t).const_sub 1).mul_const u).mul
        ((F.second _).comp t hc))).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hg (t : ℝ) : HasDerivAt g (1-t) t := by
    refine ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    norm_num
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ zero_lt_one
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t) g _
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
  apply mul_right_cancel₀ (sub_pos.mpr hc.2).ne'
  simp only [f,g,zero_mul,add_zero,one_mul,sub_self,sub_zero] at he
  linarith

end Test

theorem exp_step (r h : ℝ) :
    ∃ c ∈ Icc (0:ℝ) 1, exp (r*h^2) = 1 + h^2 * (r*exp (c*(r*h^2))) := by
  let f (t : ℝ) := exp (t*(r*h^2))
  have hd (t : ℝ) : HasDerivAt f (exp (t*(r*h^2))*(r*h^2)) t := by
    simpa using ((hasDerivAt_id' t).mul_const (r*h^2)).exp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
  simp [f] at he
  linarith

end RenewableSelfRevision.Airy
