import RenewableSelfRevision.Learning.Hazard

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Learning MeasureTheory

theorem ready (k b r t : ℝ) :
    (∫ u in (0:ℝ)..t, k*exp (-((k+b)*u))*exp (-(r*(t-u)))) =
      exp (-(r*t))*repair k (b-r) t := by
  rw [repair,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [mul_assoc, ← exp_add,mul_left_comm,← exp_add]
  congr 2
  ring

theorem complete_le_paid {k d t : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) (ht : 0 ≤ t) (b : ℝ) :
    exp (-(d*t))*repair k b t ≤ repair k (b+d) t := by
  rw [repair,repair,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht
  · exact (show Continuous (fun u => exp (-(d*t))*(k*exp (-((k+b)*u)))) by
      fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun u => k*exp (-((k+(b+d))*u))) by fun_prop).intervalIntegrable _ _
  intro u hu
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hk
  exact exp_le_exp.mpr (by nlinarith [hu.2])

theorem first_order {i j d : ℝ} (hi : 0 ≤ i) (u : ℝ) :
    (∫ s in (0:ℝ)..u, (i*exp (-((i+j+2+d)*s)))*(j*exp (-((j+1+d)*(u-s))))) =
    i*j/(i+1)*(exp (-((j+1+d)*u))-exp (-((i+j+2+d)*u))) := by
  have he (s : ℝ) : i*exp (-((i+j+2+d)*s))*(j*exp (-((j+1+d)*(u-s)))) =
    j*exp (-((j+1+d)*u))*(i*exp (-((i+1)*s))) := by
    rw [mul_mul_mul_comm,mul_mul_mul_comm j,← exp_add,← exp_add,mul_comm j i]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change _ * repair i 1 u = _
  rw [repair_eq i 1 u (by linarith),
    show -((i+j+2+d)*u) = -((j+1+d)*u)+ -((i+1)*u) by ring, Real.exp_add]
  ring

theorem two_repairs {i j d : ℝ} (hi : 0 ≤ i) (t : ℝ) :
    (∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u,
      (i*exp (-((i+j+2+d)*s)))*(j*exp (-((j+1+d)*(u-s))))) =
    i*j/(i+1)*(repair 1 (j+d) t - repair 1 (i+j+1+d) t) := by
  simp_rw [first_order (j:=j) (d:=d) hi]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((show Continuous (fun u => exp (-((j+1+d)*u))) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun u => exp (-((i+j+2+d)*u))) by fun_prop).intervalIntegrable _ _)]
  simp [repair,show 1+(j+d)=j+1+d by ring,show 1+(i+j+1+d)=i+j+2+d by ring]

theorem paid_tree {S U V : ℝ} (hs : S < 1) (hu : U < 1-S) :
    let a := U/(1-S)
    let b := V/(1-S-U)
    (1-S)*a = U ∧ (1-S)*(1-a)*b = V ∧ (1-S)*(1-a)*(1-b)=1-S-U-V ∧
    2*S+(1-S)*(a+(1-a)*(2*b))=2*S+U+2*V := by
  dsimp only
  have h : 0 < 1-S := by linarith
  have h' : 0 < 1-S-U := by linarith
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  ring

theorem transfer_tree {c l p g : ℝ} (hc : c < 1) (hg : g ≤ c) :
    let a := (c-g)/(1-g)
    let b := l*p/(1-c)
    (1-g)*a = c-g ∧ (1-g)*(1-a)*b = l*p ∧ 2*c+c*p+(1-g)*(1-a)*b = 2*c+p*(c+l) := by
  dsimp only
  have h : 0 < 1-c := by linarith
  have h' : 0 < 1-g := by linarith
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end RenewableSelfRevision.Report

