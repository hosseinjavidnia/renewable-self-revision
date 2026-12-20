import RenewableSelfRevision.Multiplier.Prediction

/-!
# Inversion on the covariance range

Restricting to the image of the Gram operator gives a genuine inverse.
The zero range is allowed. In one dimension the quotient is evaluated
directly, including zero covariance and zero mark variance.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Set
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] H) (x : H)

abbrev support := LinearMap.range (gram A)

def onSupport : support A →ₗ[ℝ] support A :=
  (gram A).restrict (fun z _ => ⟨z,rfl⟩)

theorem gram_eval (z y : V) : ⟪gram A z,y⟫_ℝ = ⟪A z,A y⟫_ℝ :=
  A.adjoint_inner_left _ _

theorem onSupport_injective : Function.Injective (onSupport A) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨z,hz⟩ h
  have hh : gram A z = 0 := congrArg Subtype.val h
  have he : A z = 0 := by
    have hu := gram_eval A z z
    rw [hh,inner_zero_left,real_inner_self_eq_norm_sq] at hu
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu.symm)
  obtain ⟨y,hy⟩ := hz
  have hu := gram_eval A y z
  rw [hy,he,inner_zero_right,real_inner_self_eq_norm_sq] at hu
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hu))

def nonsingular : support A ≃ₗ[ℝ] support A :=
  LinearEquiv.ofBijective (onSupport A) ⟨onSupport_injective A,
    LinearMap.injective_iff_surjective.mp (onSupport_injective A)⟩

def covector : support A := ⟨covarianceVector A x,normal_solution A x⟩

theorem fraction_inverse :
    fraction A x = ⟪covector A x,(nonsingular A).symm (covector A x)⟫_ℝ / ‖x‖^2 := by
  have h := (nonsingular A).apply_symm_apply (covector A x)
  have he : gram A ((nonsingular A).symm (covector A x)) = covarianceVector A x :=
    congrArg Subtype.val h
  rw [fraction,explained_eq A x he]
  rfl

theorem scalar_fraction (D : ℝ →ₗ[ℝ] H) :
    fraction D x = ⟪x,D 1⟫_ℝ^2 / (‖x‖^2 * ‖D 1‖^2) := by
  obtain ⟨z,hz⟩ := fit_mem D x
  have hd : D z = z • D 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  have hc : ⟪x,D 1⟫_ℝ = z * ‖D 1‖^2 := by
    rw [fit_cross,← hz,hd,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have he : explained D x = z^2 * ‖D 1‖^2 := by
    rw [explained,← hz,hd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [fraction,he,hc]
  by_cases h : ‖D 1‖ = 0
  · simp [h]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  field_simp

end RenewableSelfRevision.Multiplier

