import RenewableSelfRevision.HistoricalFieldAudit.Drift
import RenewableSelfRevision.HistoricalFieldAudit.Future

/-! Innovation energy bound independently of dependence of the subsequent uptake. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

theorem gaussian_second {X Z : A → ℝ} (m : Mode) (h : ℝ≥0)
    (hx : MemLp X 2 μ) (hz : HasLaw Z (gaussianReal 0 (m.var h)) μ)
    (hi : IndepFun X Z μ) :
    MemLp (fun x => m.c h * X x + Z x) 2 μ ∧
    (∫ x, (m.c h * X x + Z x)^2 ∂μ) =
      m.c h ^2 * (∫ x, X x ^2 ∂μ) + (m.var h : ℝ) := by
  letI : HasGaussianLaw Z μ := by
    constructor
    rw [hz.map_eq]
    infer_instance
  have h2 : MemLp Z 2 μ := HasGaussianLaw.memLp_two
  have h0 : (∫ x, Z x ∂μ) = 0 := by rw [hz.integral_eq];exact integral_id_gaussianReal
  have hsq : (∫ x, Z x ^2 ∂μ) = (m.var h : ℝ) := by
    have e := hz.variance_eq
    rw [variance_eq_sub h2,variance_id_gaussianReal,h0] at e
    simpa using e
  have hc : (∫ x, X x * Z x ∂μ) = 0 := by
    have he := hi.integral_mul_eq_mul_integral hx.1 h2.1
    rw [h0,mul_zero] at he
    exact he
  refine ⟨(hx.const_mul _).add h2,?_⟩
  have eq (x) : (m.c h * X x + Z x)^2 =
      m.c h ^2 * (X x)^2 + (2*m.c h)*(X x * Z x) + (Z x)^2 := by ring
  simp_rw [eq]
  have hi₁ := (hx.integrable_sq).const_mul (m.c h^2)
  have hi₂ : Integrable (fun x => 2*m.c h*(X x * Z x)) μ :=
    (hx.integrable_mul h2).const_mul _
  have hi₃ : Integrable (fun x => m.c h^2*X x^2 + 2*m.c h*(X x*Z x)) μ := hi₁.add hi₂
  rw [integral_add hi₃ h2.integrable_sq,integral_add hi₁ hi₂,integral_const_mul,
    integral_const_mul,hc,hsq,mul_zero,add_zero]

theorem energy_step {ι : Type*} [Fintype ι] {X Z : A → ι → ℝ} (m : ι → Mode)
    (h : ℝ≥0) {a : ℝ} (ha : ∀ i, a ≤ (m i).a)
    (hx : ∀ i, MemLp (fun x => X x i) 2 μ)
    (hz : ∀ i, HasLaw (fun x => Z x i) (gaussianReal 0 ((m i).var h)) μ)
    (hi : ∀ i, IndepFun (fun x => X x i) (fun x => Z x i) μ) :
    Integrable (fun x => ∑ i, ((m i).c h * X x i + Z x i)^2) μ ∧
    (∫ x, ∑ i, ((m i).c h * X x i + Z x i)^2 ∂μ) ≤
      exp (-2*a*h)*(∫ x, ∑ i, X x i ^2 ∂μ) + h * ∑ i, (m i).σ^2 := by
  have hstep (i) := gaussian_second (m i) h (hx i) (hz i) (hi i)
  have hm (i) := (hstep i).1.integrable_sq
  refine ⟨integrable_finset_sum _ (fun i _ => hm i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hm i),
    integral_finset_sum _ (fun i _ => (hx i).integrable_sq),Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(hstep i).2,mul_comm (h:ℝ),Mode.c_sq]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg (fun _ => sq_nonneg _))) ((m i).var_upper h)
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (ha i) (NNReal.coe_nonneg h)]

end RenewableSelfRevision.HistoricalFieldAudit
