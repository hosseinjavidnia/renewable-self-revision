import RenewableSelfRevision.Trace.Ground

/-! Regression on mutually orthogonal resource rows in the driver space. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Set Filter Topology
open scoped InnerProductSpace
variable {F ι V H : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (D : Data F ι) (L : (ι → ℝ) →ₗ[ℝ] V) (A : V →ₗ[ℝ] H)
open Multiplier
variable (R : ι → H) (B : V →ₗ[ℝ] H) (σ : ι → ℝ)

def combine : (ι → ℝ) →ₗ[ℝ] H where
  toFun t := ∑ i, t i • R i
  map_add' t s := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c t := by simp [Finset.smul_sum,mul_smul]

def pull : (ι → ℝ) →ₗ[ℝ] V := B.adjoint.comp (combine R)

def regress : V →ₗ[ℝ] (ι → ℝ) where
  toFun z i := ⟪R i,B z⟫_ℝ / σ i
  map_add' x y := by ext; simp [inner_add_right,add_div]
  map_smul' c x := by ext; simp [real_inner_smul_right,mul_div_assoc]

def residual : V →ₗ[ℝ] H := B - (combine R).comp (regress R B σ)

theorem pull_eval (t : ι → ℝ) (z : V) :
    ⟪pull R B t,z⟫_ℝ = ∑ i, t i * ⟪R i,B z⟫_ℝ := by
  simp [pull,LinearMap.adjoint_inner_left,combine,sum_inner,real_inner_smul_left]

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ V] in
theorem residual_eval (x : H) (z : V) :
    ⟪x,residual R B σ z⟫_ℝ = ⟪x,B z⟫_ℝ - ∑ i, ⟪R i,B z⟫_ℝ / σ i * ⟪x,R i⟫_ℝ := by
  simp [residual,combine,regress,inner_sub_right,inner_sum,real_inner_smul_right]

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ V] in
theorem orthogonal (hσ : ∀ i, 0 < σ i)
    (hd : ∀ i, ⟪R i,R i⟫_ℝ = σ i) (ho : ∀ i j, i ≠ j → ⟪R i,R j⟫_ℝ = 0)
    (z : V) (i : ι) : ⟪R i,residual R B σ z⟫_ℝ = 0 := by
  rw [residual_eval,Finset.sum_eq_single i,hd,div_mul_cancel₀ _ (hσ i).ne',sub_self]
  · intro j _ hj
    rw [ho i j (Ne.symm hj), mul_zero]
  · simp

theorem residual_covariance (hσ : ∀ i, 0 < σ i)
    (hd : ∀ i, ⟪R i,R i⟫_ℝ = σ i) (ho : ∀ i j, i ≠ j → ⟪R i,R j⟫_ℝ = 0)
    (z w : V) : ⟪gram (residual R B σ) z,w⟫_ℝ =
      ⟪B z,B w⟫_ℝ - ∑ i, ⟪R i,B z⟫_ℝ * ⟪R i,B w⟫_ℝ / σ i := by
  rw [gram_eval,real_inner_comm,residual_eval]
  simp_rw [real_inner_comm (R _),orthogonal R B σ hσ hd ho]
  simp only [mul_zero,Finset.sum_const_zero,sub_zero]
  rw [real_inner_comm,residual_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (R i) (B z)]
  ring

end RenewableSelfRevision.Trace
