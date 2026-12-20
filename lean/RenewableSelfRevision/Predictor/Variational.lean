import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

noncomputable section
namespace RenewableSelfRevision.Predictor
open Real MeasureTheory InformationTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def testFun (x t : ℝ) := x*t + 1 - exp t

def testAt (n : ℕ) (x : ℝ) :=
  if x = 0 then -(n:ℝ) else if |log x| ≤ n then log x else 0

theorem test_le {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : testFun x t ≤ klFun x := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,testFun,klFun]
    linarith [exp_pos t]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (t-log x)) hx
  rw [exp_sub,exp_log h,div_mul_cancel₀ _ h.ne'] at he
  rw [klFun,testFun]
  linarith

theorem test_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ testFun x (testAt n x) := by
  rw [testAt]
  split
  · rename_i h
    rw [h,testFun,zero_mul,zero_add]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))
  rename_i h
  split
  · rw [testFun,exp_log (lt_of_le_of_ne hx (Ne.symm h))]
    exact klFun_nonneg hx
  simp [testFun]

theorem test_bound (x : ℝ) (n : ℕ) : |testAt n x| ≤ n := by
  rw [testAt]
  split
  · simp
  split <;> simp_all

theorem test_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => ENNReal.ofReal (testFun x (testAt n x))) atTop
      (𝓝 (ENNReal.ofReal (klFun x))) := by
  apply ENNReal.tendsto_ofReal
  rcases hx.eq_or_lt with he|he
  · rw [←he]
    simpa [testFun,testAt,klFun,Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_sub 1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |log x|)] with n hn
  simp [testFun,testAt,he.ne',hn,exp_log he,klFun]

theorem bounded_test {f : X → ℝ} {a : ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ a) :
    Integrable f μ ∧ Integrable (fun x => exp (f x)) μ := by
  exact ⟨Integrable.of_bound hf.aestronglyMeasurable a (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs];exact h x),
    Integrable.of_bound hf.exp.aestronglyMeasurable (exp a) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_exp];exact exp_le_exp.mpr (le_trans (le_abs_self _) (h x)))⟩

theorem ofReal_test {f : X → ℝ} {a : ℝ} (hac : μ ≪ ν) (hf : Measurable f)
    (h : ∀ x, |f x| ≤ a) (he : ∀ x, 0 ≤ testFun (μ.rnDeriv ν x).toReal (f x)) :
    (∫⁻ x, ENNReal.ofReal (testFun (μ.rnDeriv ν x).toReal (f x)) ∂ν) =
    ENNReal.ofReal ((∫ x, f x ∂μ) + ν.real univ - ∫ x, exp (f x) ∂ν) := by
  have ha := (integrable_rnDeriv_smul_iff hac).mpr ((bounded_test hf h).1)
  have hb : Integrable (fun x => exp (f x)) ν := (bounded_test hf h).2
  have hc := (ha.add (integrable_const (1:ℝ))).sub hb
  refine (ofReal_integral_eq_lintegral_ofReal hc (Eventually.of_forall he)).symm.trans ?_
  rw [integral_sub' (ha.add (integrable_const _)) hb,integral_add' ha (integrable_const _),
    integral_rnDeriv_smul hac,integral_const,smul_eq_mul,mul_one]

theorem variational_kl {d : ℝ≥0∞} (hac : μ ≪ ν)
    (h : ∀ (f : X → ℝ) (a : ℝ), Measurable f → (∀ x, |f x| ≤ a) →
      ENNReal.ofReal ((∫ x, f x ∂μ) + ν.real univ - ∫ x, exp (f x) ∂ν) ≤ d) :
    klDiv μ ν ≤ d := by
  rw [klDiv_eq_lintegral_klFun,if_pos hac]
  let q := fun n x => testAt n (μ.rnDeriv ν x).toReal
  let g := fun n x => ENNReal.ofReal (testFun (μ.rnDeriv ν x).toReal (q n x))
  have hm (n : ℕ) : Measurable (q n) := by
    unfold q testAt
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  have hg (n : ℕ) : Measurable (g n) := by unfold g testFun; fun_prop
  refine le_trans (le_of_eq ?_) ((lintegral_liminf_le (μ:=ν) hg).trans
    (liminf_le_of_le (by isBoundedDefault) ?_))
  · exact lintegral_congr_ae (Eventually.of_forall fun x =>
      (test_limit (x:=(μ.rnDeriv ν x).toReal) ENNReal.toReal_nonneg).liminf_eq.symm)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  apply hn.trans
  exact (ofReal_test hac (hm n) (fun x => test_bound _ n)
    (fun x => test_nonneg ENNReal.toReal_nonneg n)).trans_le
      (h _ _ (hm n) (fun x => test_bound _ n))

end RenewableSelfRevision.Predictor


