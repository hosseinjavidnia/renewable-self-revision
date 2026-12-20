import RenewableSelfRevision.HistoricalFieldAudit.Future

/-! A direct exponential maximal test for an OU mode. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Mode
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable (m : Mode)

theorem exp_int (s : ℝ≥0) (u : ℝ) :
    Integrable (fun ω => Real.exp (u * m.Z s ω)) gaussianLimit := by
  have h := (m.Zlaw s).integrable_comp_of_integrable
    (integrable_exp_mul_gaussianReal (μ:=0) (v:=m.var s) u)
  exact h

theorem cosh_int (s : ℝ≥0) (u : ℝ) :
    Integrable (fun ω => Real.cosh (u * m.Z s ω)) gaussianLimit := by
  simp only [Real.cosh_eq,← neg_mul]
  exact ((m.exp_int s u).add (m.exp_int s (-u))).div_const _

def evt (s : ℝ≥0) (A : Set Path) := m.past s ⁻¹' A

theorem exp_step (s h : ℝ≥0) (A : Set Path) (ha : MeasurableSet A) (u : ℝ) :
    (∫ ω in m.evt s A, Real.exp (u * m.Z (s+h) ω) ∂gaussianLimit) =
    (∫ ω in m.evt s A, Real.exp (u*m.c h * m.Z s ω) ∂gaussianLimit) *
      Real.exp (m.var h * u^2 / 2) := by
  let f (w : Path) := Real.exp (u * m.c h * (m.c s * w (m.U s)))
  let g (x : ℝ) := Real.exp (u*x)
  have hf : Measurable (A.indicator f) := Measurable.indicator (by
    unfold f
    exact (measurable_const.mul (measurable_const.mul
      (Wiener.eval_measurable _))).exp) ha
  have hg : Measurable g := by unfold g; fun_prop
  have hfr : Measurable (m.fresh s h) := (m.innovation s h).measurable
  have hi := ((m.independent s h).comp hf hg).integral_mul_eq_mul_integral
    (hf.comp (m.past_measurable s)).aestronglyMeasurable
    (hg.comp hfr).aestronglyMeasurable
  have ht : A.indicator f ∘ m.past s =
      (m.evt s A).indicator (fun ω => Real.exp (u*m.c h*m.Z s ω)) := by
    funext ω
    by_cases hw : m.past s ω ∈ A
    · rw [Function.comp_apply,Set.indicator_of_mem hw,Set.indicator_of_mem (show ω ∈ m.evt s A from hw)]
      simp [f,past,Wiener.stopped,raw,Z]
    · rw [Function.comp_apply,Set.indicator_of_notMem hw,
        Set.indicator_of_notMem (show ω ∉ m.evt s A from hw)]
  have he : (∫ ω, (g ∘ m.fresh s h) ω ∂gaussianLimit) = Real.exp (m.var h * u^2 / 2) := by
    simpa only [zero_mul,zero_add] using mgf_gaussianReal (m.innovation s h).map_eq u
  have hm : MeasurableSet (m.evt s A) := m.past_measurable s ha
  rw [ht,he,integral_indicator hm] at hi
  rw [← hi,← integral_indicator (show MeasurableSet (m.evt s A) from hm)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases hw : ω ∈ m.evt s A
  · simp only [Pi.mul_apply,Function.comp_apply,Set.indicator_of_mem hw,g,fresh,← Real.exp_add]
    congr 1; ring
  · simp [hw]

theorem cosh_step (s h : ℝ≥0) (A : Set Path) (ha : MeasurableSet A) (u : ℝ) :
    (∫ ω in m.evt s A, Real.cosh (u * m.Z (s+h) ω) ∂gaussianLimit) =
    (∫ ω in m.evt s A, Real.cosh (u*m.c h * m.Z s ω) ∂gaussianLimit) *
      Real.exp (m.var h * u^2 / 2) := by
  simp only [Real.cosh_eq,← neg_mul,integral_div]
  rw [integral_add (m.exp_int (s+h) u).integrableOn (m.exp_int (s+h) (-u)).integrableOn,
    integral_add (m.exp_int s (u*m.c h)).integrableOn
      (m.exp_int s (-u*m.c h)).integrableOn,m.exp_step s h A ha,m.exp_step s h A ha,neg_sq]
  ring

def test (u : ℝ) (s : ℝ≥0) (ω : Ω) :=
  Real.exp (-(m.σ^2*s*u^2/2)) * Real.cosh (u*m.Z s ω)

theorem test_int (u : ℝ) (s : ℝ≥0) : Integrable (m.test u s) gaussianLimit :=
  (m.cosh_int s u).const_mul _

theorem test_pos (u : ℝ) (s : ℝ≥0) (ω : Ω) : 0 < m.test u s ω :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem test_step (s h : ℝ≥0) (A : Set Path) (ha : MeasurableSet A) (u : ℝ) :
    (∫ ω in m.evt s A, m.test u (s+h) ω ∂gaussianLimit) ≤
      ∫ ω in m.evt s A, m.test u s ω ∂gaussianLimit := by
  unfold test
  rw [integral_const_mul,integral_const_mul,m.cosh_step s h A ha,mul_left_comm,
    ← Real.exp_add,mul_comm]
  apply mul_le_mul _ _ (integral_nonneg (fun _ => (Real.cosh_pos _).le)) (Real.exp_pos _).le
  · rw [Real.exp_le_exp,NNReal.coe_add]
    nlinarith [mul_le_mul_of_nonneg_right (m.var_upper h) (sq_nonneg u)]
  · refine integral_mono (m.cosh_int s (u*m.c h)).integrableOn (m.cosh_int s u).integrableOn
      fun ω => ?_
    have h₁ := m.cpos h
    have h₂ : m.c h ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr m.ha.le) (NNReal.coe_nonneg _))
    apply Real.cosh_le_cosh.mpr
    rw [mul_right_comm,abs_mul,abs_of_pos h₁]
    exact mul_le_of_le_one_right (abs_nonneg _) h₂

theorem test_initial (u : ℝ) :
    (∫ ω, m.test u 0 ω ∂gaussianLimit) = 1 := by
  have e := (m.Zlaw 0).map_eq
  have ev : m.var 0 = 0 := by apply NNReal.eq; simp [m.var_eq]
  rw [ev,gaussianReal_zero_var] at e
  simp only [test,NNReal.coe_zero,mul_zero,zero_mul,zero_div,neg_zero,Real.exp_zero,one_mul]
  rw [← integral_map (m.Zlaw 0).measurable.aemeasurable
    (f:=fun x => Real.cosh (u*x)) (by fun_prop),e]
  simp

end RenewableSelfRevision.HistoricalFieldAudit.Mode
