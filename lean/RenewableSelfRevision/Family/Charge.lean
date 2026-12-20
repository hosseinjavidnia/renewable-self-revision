import RenewableSelfRevision.Family.Assembly
noncomputable section
namespace RenewableSelfRevision.Family
open Topology Predictor Replacement MeasureTheory Filter Set Finset Real Matrix
open scoped Matrix.Norms.Operator Classical
variable {b g d L s : ℝ}

def generator (b g d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-(b+d),b;g,-(g+d)]
def value (s b g d L : ℝ) :=
  s*b*(g/(b+g)*area d L + b/(b+g)*area (b+g+d) L)

theorem legal (hb : 0 < b) (hg : 0 < g) (hd : 0 < d) :
    Killed (generator b g d) := by
  constructor
  · intro i j h
    fin_cases i <;>fin_cases j <;>simp [generator] at * <;>linarith
  intro i
  fin_cases i <;>simp [generator,Fin.sum_univ_two] <;>linarith

theorem charged_now (hb : 0 < b) (hg : 0 < g) (d t : ℝ) :
    flow (generator b g d) t 0 0 =
      g/(b+g)*exp (-(d*t)) + b/(b+g)*exp (-((b+g+d)*t)) := by
  let Q := generator b g d
  let C : Matrix (Fin 2) (Fin 1) ℝ := !![g;g]
  let D : Matrix (Fin 2) (Fin 1) ℝ := !![b;-g]
  have hc : Q*C = (-d) • C := by
    ext i j
    fin_cases i <;>fin_cases j <;>simp [Q,C,generator,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
  have he : Q*D = (-(b+g+d)) • D := by
    ext i j
    fin_cases i <;>fin_cases j <;>simp [Q,D,generator,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
  have hh := congrArg (fun M => M 0 0) (eigen hc t)
  have hk := congrArg (fun M => M 0 0) (eigen he t)
  simp [C,D,Q,Matrix.mul_apply,Fin.sum_univ_two] at hh hk
  field_simp
  rw [mul_comm t (b+g+d)]
  linarith

theorem cycle (hb : 0 < b) (hg : 0 < g) (hd : 0 < d) (hl : 0 ≤ L) (s : ℝ) :
    reward 0 (generator b g d) ![b,0] (fun _ _ => s) L = value s b g d L := by
  have he (t : ℝ) : rate 0 (flow (generator b g d) t) ![b,0] (fun _ _ => s) t =
      s*b*(g/(b+g)*exp (-(d*t)) + b/(b+g)*exp (-((b+g+d)*t))) := by
    simp [rate,Fin.sum_univ_two,charged_now hb hg]
    ring
  unfold reward
  simp_rw [he]
  rw [←intervalIntegral.integral_of_le hl,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((show Continuous _ by fun_prop).intervalIntegrable _ _)
      ((show Continuous _ by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    area_eq hd,area_eq (by positivity)]
  rfl
theorem at_infinity (hd : 0 < d) :
    Tendsto (area d) atTop (𝓝 (1/d)) := by
  have hh : Tendsto (fun u : ℝ => -(d*u)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hd)
  simpa only [sub_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_exp_atBot.comp hh)).div_const d

theorem limit (hb : 0 < b) (hg : 0 < g) (hd : 0 < d) (s : ℝ) :
    Tendsto (value s b g d) atTop (𝓝 (s*b*(g+d)/(d*(b+g+d)))) := by
  have hh := (((at_infinity hd).const_mul (g/(b+g))).add
    ((at_infinity (show 0 < b+g+d by positivity)).const_mul (b/(b+g)))).const_mul (s*b)
  convert hh using 2
  field_simp
  ring

theorem vary (L T : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
      value (exp (-(x.2.2.2.1*T))*x.2.2.2.2) x.1 x.2.1 x.2.2.1 L)
      {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1} := by
  intro x hx
  obtain ⟨hb,hg,hd⟩ := hx
  unfold value area
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch:=positivity))

end RenewableSelfRevision.Family
