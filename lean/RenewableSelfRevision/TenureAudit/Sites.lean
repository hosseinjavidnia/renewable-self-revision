import RenewableSelfRevision.TenureAudit.Suspension

noncomputable section
namespace RenewableSelfRevision.Tenure.Snapshot
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω × ℝ → ℝ} {D : Ω → ℝ} {θ : Ω → Ω} {t : ℝ}

variable {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ} [IsProbabilityMeasure μ]

def fraction (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (n:ℝ)⁻¹ * ∑ i, X i ω

theorem sites (hn : 0 < n) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0:ℝ) 1)
    (hi : iIndepFun X μ) (he : ∀ i, ∫ ω, X i ω ∂μ = p) :
    (∫ ω, fraction X ω ∂μ) = p ∧ Var[fraction X; μ] ≤ 1/(4*n) ∧
    ∀ ε : ℝ, 0 < ε → μ {ω | ε ≤ |fraction X ω - p|} ≤ ENNReal.ofReal (1/(4*n)/ε^2) := by
  have hl (i) := memLp_of_bounded (hb i) (hm i).aestronglyMeasurable 2
  have hnn : 0 < (n:ℝ) := by exact_mod_cast hn
  have heq : (∫ ω, fraction X ω ∂μ) = p := by
    unfold fraction
    rw [integral_const_mul,
      integral_finset_sum _ (fun i _ => (hl i).integrable (by norm_num))]
    simp [he,hn.ne']
  have hv : Var[fraction X; μ] ≤ 1/(4*n) := by
    have hu : ∑ i, Var[X i; μ] ≤ ∑ _ : Fin n, ((1-0:ℝ)/2)^2 :=
      Finset.sum_le_sum fun i _ => variance_le_sq_of_bounded (hb i) (hm i).aemeasurable
    have hv := IndepFun.variance_sum (X:=X) (s:=Finset.univ)
      (fun i _ => hl i) (fun _ _ _ _ hij => hi.indepFun hij)
    rw [show fraction X = fun ω => (n:ℝ)⁻¹ * (∑ i, X i) ω by
      ext; simp [fraction,Finset.sum_apply],variance_mul,hv]
    refine le_trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by field_simp; ring)
  refine ⟨heq,hv,fun ε hε => ?_⟩
  have hmp : MemLp (fraction X) 2 μ :=
    (memLp_finset_sum Finset.univ (fun i _ => hl i)).const_mul _
  have hh := meas_ge_le_variance_div_sq hmp hε
  rw [heq] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _)))

end RenewableSelfRevision.Tenure.Snapshot
