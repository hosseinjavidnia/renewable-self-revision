import RenewableSelfRevision.Replacement.Lifetime
noncomputable section
namespace RenewableSelfRevision.Replacement
open Matrix Predictor Counting Learning Real
open scoped Matrix.Norms.Operator Classical

variable {A S : Type*} [Fintype A] [Fintype S] {Q : Matrix A A ℝ} {B : Matrix A S ℝ}
  {r q d t : ℝ}

theorem eigen (h : Q * B = (-r) • B) (t : ℝ) :
    flow Q t * B = exp (-(r*t)) • B := by
  let f : ℝ → Matrix A S ℝ := fun u => exp (r*u) • (flow Q u * B)
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have hu := (right B).hasFDerivAt.comp_hasDerivAt u (forward Q u)
    change HasDerivAt (fun v => flow Q v * B) (flow Q u * Q * B) u at hu
    rw [Matrix.mul_assoc,h,Matrix.mul_smul] at hu
    have he : HasDerivAt (fun v => exp (r*v)) (exp (r*u) * r) u := by
      simpa using ((hasDerivAt_id' u).const_mul r).exp
    convert he.smul hu using 1
    rw [smul_smul,mul_neg,neg_smul,neg_add_cancel]
  have hh := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  unfold f at hh
  rw [mul_zero,exp_zero,one_smul,flow_zero,Matrix.one_mul] at hh
  conv_rhs => rw [←hh,smul_smul,←exp_add,neg_add_cancel,exp_zero,one_smul]

def area (r t : ℝ) := (1-exp (-(r*t)))/r

theorem area_eq (hr : 0 < r) (t : ℝ) :
    (∫ s in (0:ℝ)..t, exp (-(r*s))) = area r t := by
  simpa only [show (1:ℝ)+(r-1)=r by ring,repair,one_mul,one_div,
    inv_mul_eq_div,area] using repair_eq 1 (r-1) t (by linarith)

theorem one_column (h : Q * B = (-r) • B) (hr : 0 < r) (ht : 0 ≤ t) :
    upperRight (flow (generator Q B) t) = area r t • B := by
  rw [first_return Q B ht]
  simp_rw [eigen h]
  rw [intervalIntegral.integral_smul_const,area_eq hr]

theorem intact (hr : 0 < r) (hq : 0 < q) (hl : q < 1) (ht : 0 < t) (d : ℝ) :
    q * repair r d t < repair (r*q) d t := by
  have he (u : ℝ) (hu : 0 < u) :
      q*(r * exp (-((r+d)*u))) < r*q * exp (-((r*q+d)*u)) := by
    rw [←mul_assoc,mul_comm q]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg
      (mul_lt_mul_of_pos_right (by nlinarith) hu))) (by positivity)
  rw [repair,←intervalIntegral.integral_const_mul,repair]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    (by fun_prop) (by fun_prop) (fun u hu => (he u hu.1).le) ⟨t,⟨ht.le,le_rfl⟩,he t ht⟩

theorem two_columns {C : Matrix A S ℝ} (h : Q * B = (-r) • B) (g : Q * C = (-d) • C)
    (hr : 0 < r) (hd : 0 < d) (ht : 0 ≤ t) :
    upperRight (flow (generator Q (B+C)) t) = area r t • B + area d t • C := by
  rw [first_return Q _ ht]
  simp_rw [Matrix.mul_add,eigen h,eigen g]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun u : ℝ => exp (-(r*u)) • B) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun u : ℝ => exp (-(d*u)) • C) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,area_eq hr,area_eq hd]

theorem single (ht : 0 ≤ t) :
    upperRight (flow (generator (A:=Fin 1) (S:=Fin 1) !![-0.24] !![0.01]) t) 0 0 =
      0.01 * area 0.24 t := by
  rw [one_column (r:=0.24) _ (by norm_num) ht]
  · simp [mul_comm]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.mul_apply]

theorem double (ht : 0 ≤ t) :
    upperRight (flow (generator (A:=Fin 2) (S:=Fin 1) !![-0.24,0.09;0.09,-0.24]
      !![0.01;0.09]) t) 0 0 =
      0.05 * area 0.15 t - 0.04 * area 0.33 t := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-0.24,0.09;0.09,-0.24]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![0.05;0.05]
  let C : Matrix (Fin 2) (Fin 1) ℝ := !![-0.04;0.04]
  have hb : Q * B = (-0.15:ℝ) • B := by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [Matrix.mul_apply,Q,B,Fin.sum_univ_two]
  have hc : Q * C = (-0.33:ℝ) • C := by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [Matrix.mul_apply,Q,C,Fin.sum_univ_two]
  have he : !![0.01;0.09] = B+C := by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [B,C]
  rw [he,two_columns hb hc (by norm_num) (by norm_num) ht]
  simp [B,C]
  ring

end RenewableSelfRevision.Replacement
