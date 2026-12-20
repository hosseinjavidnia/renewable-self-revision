import RenewableSelfRevision.HistoricalFormation.Diagram

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Real Matrix
open scoped Matrix.Norms.Operator

def half (c d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c+d,t;t,c-d]
def full (c d t : ℝ) := half c (-d) t * half c d t

theorem detStep (c d t : ℝ) : (half c d t).det = c^2-d^2-t^2 := by
  simp [half,Matrix.det_fin_two]
  ring

theorem unit {c d t : ℝ} (h : c^2-d^2-t^2=1) :
    (full c d t).det = 1 ∧ (full c d t).trace = 2+4*t^2 := by
  rw [full,Matrix.det_mul,detStep,detStep,neg_sq,h,one_mul]
  refine ⟨rfl,?_⟩
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, half]
  linarith

theorem hyperbolic {h q : ℝ} (hh : 0 < h) (z : ℝ) :
    let r := R h q
    (cosh z)^2 - (h/r*sinh z)^2 - (q/r*sinh z)^2 = 1 := by
  dsimp
  have hr : 0 < R h q := by unfold R; positivity
  have he : (R h q)^2=h^2+q^2 := sq_sqrt (by positivity)
  rw [cosh_sq]
  field_simp
  nlinarith [congrArg (fun x => x * sinh z ^ 2) he]

theorem roots {c d t u : ℝ} (h : c^2-d^2-t^2=1) :
    let M := full c d t
    u^2-M.trace*u+M.det = (u-exp (2*arsinh t)) * (u-exp (-(2*arsinh t))) := by
  obtain ⟨hd,ht⟩ := unit h
  have he : exp (2*arsinh t) + exp (-(2*arsinh t)) = 2+4*t^2 := by
    have hu := cosh_sq (arsinh t)
    rw [sinh_arsinh] at hu
    have hh := cosh_two_mul (arsinh t)
    rw [cosh_eq,sinh_arsinh] at hh
    linarith
  have hi : exp (2*arsinh t) * exp (-(2*arsinh t)) = 1 := by
    rw [← exp_add,add_neg_cancel,exp_zero]
  dsimp
  rw [hd,ht]
  linarith [congrArg (fun x => u*x) he]

theorem transform {x y d a b t p : ℝ} {Y D : ℝ → ℝ} (hy : Y t = y)
    (hd : D t = d) (hp : d ≠ 0) (hY : HasDerivAt Y (a*y+b*x) t)
    (hD : HasDerivAt D (p*(x+y)) t) :
    HasDerivAt (fun t => Y t / D t)
      (a*(y/d)+b*(x/d)-p*(x/d+y/d)*(y/d)) t := by
  have hh := hY.div hD (hd ▸ hp)
  rw [hy,hd] at hh
  convert hh using 1
  field_simp

end RenewableSelfRevision.HistoricalFormation.Floquet
