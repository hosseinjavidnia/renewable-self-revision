import RenewableSelfRevision.Response.Compatible

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning
open scoped RealInnerProductSpace

theorem full_obstruction {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] {U J : E →L[ℝ] EuclideanSpace ℝ I} {d : E} {r ε γ : ℝ}
    (hu : ‖U-J‖ ≤ ε) (hd : ‖d‖ ≤ r) (hi : ∀ i, γ ≤ U d i) (i : I)
    (hj : J d i = 0) : γ ≤ ε*r := by
  have hh := projected_error hu hd i
  rw [hj,sub_zero] at hh
  exact (hi i).trans ((le_abs_self _).trans hh)

theorem exact_retention {α : ℝ} (hα : 0 < α) (h : α ≤ 1/4) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let d := activeStep α
    guardValue (t • d) = guardValue 0 ∧
    fderiv ℝ guardValue 0 (t • d) = 0 ∧
    lossControl dualLoss 0 dualGrad 2 (t • d) ∧
    ‖t • d‖ ≤ ‖d‖ ∧
    (∀ i, |(t • d) i| < 1/2) := by
  have he : t • activeStep α = activeStep (t*α) := by
    rw [activeStep,activeStep,smul_smul,mul_neg]
  have hu := mul_nonneg ht.1 hα.le
  have hv := (mul_le_of_le_one_left hα.le ht.2).trans h
  dsimp only
  refine ⟨by rw [he,guard_exact],(compatible_iff _).mpr ?_,?_,?_,?_⟩
  · rw [he,shared_range,step_apply,step_apply]
  · rw [he]
    rcases hu.eq_or_lt with hh|hh
    · simp [←hh,activeStep,lossControl]
    exact dual_control hh
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  intro i
  rw [he,step_apply,abs_of_nonneg (mul_nonneg hu slope_pos.le)]
  nlinarith [slope_lt]

theorem accept_all (a H s : ℝ) :
    IsGreatest {t ∈ Set.Icc (0:ℝ) 1 | charge a H (t*s) ≤ 1 * charge a H s} 1 :=
  ⟨⟨Set.right_mem_Icc.mpr zero_le_one,by simp⟩,fun _ ht => ht.1.2⟩

theorem loose_certificate {α : ℝ} (hα : 0 < α) (h : α ≤ 1/4) :
    ∃ L ≥ (1:ℝ), (∀ i, responsePair i 0 < responsePair i (activeStep α)) ∧
      baseSlope*(α*baseSlope)-L*‖activeStep α‖^2/2 < 0 := by
  have hh := gains hα h
  refine ⟨2/α,(le_div_iff₀ hα).mpr (by linarith),fun i => ?_,?_⟩
  · linarith [hh.1,hh.2 i]
  rw [step_norm]
  field_simp
  have := slope_pos
  nlinarith [mul_pos hα (sq_pos_of_pos slope_pos)]

end RenewableSelfRevision.Response
