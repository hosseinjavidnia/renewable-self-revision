import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace RenewableSelfRevision.Report

open scoped Classical

theorem pooled_ratio {a b x y : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun t => (a+t*(x-a))/(b+t*(y-b))) ((x-(a/b)*y)/b) 0 := by
  have ha := ((hasDerivAt_id' (0:ℝ)).mul_const (x-a)).const_add a
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (y-b)).const_add b
  convert HasDerivAt.fun_div ha hd (by simpa) using 1
  simp only [zero_mul,add_zero,one_mul]
  field_simp
  ring

theorem pooled_product {a b c : ℝ → ℝ} {d e f : ℝ}
    (h : HasDerivAt a d 0) (k : HasDerivAt b e 0) (r : HasDerivAt c f 0) :
    HasDerivAt (fun t => a t*b t) (d*b 0+a 0*e) 0 ∧
    HasDerivAt (fun t => a t*b t*c t) (d*b 0*c 0+a 0*e*c 0+a 0*b 0*f) 0 := by
  refine ⟨h.mul k,?_⟩
  convert (h.mul k).mul r using 1
  simp only [Pi.mul_apply]
  ring

theorem cancellation {n O D A C : ℝ} (h : D ≠ 0) (g : A ≠ 0) :
    O/n*(A/D)*(C/A) = O/n*(C/D) := by
  by_cases hn : n=0
  · simp [hn]
  field_simp

end RenewableSelfRevision.Report


