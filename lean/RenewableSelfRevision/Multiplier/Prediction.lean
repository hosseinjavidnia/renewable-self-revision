import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear prediction on the driving Gaussian space

A price z has driver vector A z. Orthogonal projection onto the image of
A deals with zero prices and redundant mark coordinates without any
full-rank assumption.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Set
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : V →ₗ[ℝ] H) (x : H)

def fit := (LinearMap.range A).starProjection x

def explained := ‖fit A x‖^2

def fraction := explained A x / ‖x‖^2

theorem fit_mem : fit A x ∈ LinearMap.range A :=
  ((LinearMap.range A).orthogonalProjection x).property

theorem fit_cross (z : V) : ⟪x,A z⟫_ℝ = ⟪fit A x,A z⟫_ℝ := by
  have he := Submodule.starProjection_inner_eq_zero x (A z)
    (show A z ∈ LinearMap.range A from ⟨z,rfl⟩)
  rw [inner_sub_left] at he
  exact sub_eq_zero.mp he

theorem fit_inner : ⟪x,fit A x⟫_ℝ = explained A x := by
  obtain ⟨z,hz⟩ := fit_mem A x
  rw [← hz,fit_cross,hz,real_inner_self_eq_norm_sq]
  rfl

theorem explained_bound : explained A x ≤ ‖x‖^2 := by
  have h := norm_sub_sq_real x (fit A x)
  rw [fit_inner] at h
  unfold explained at *
  linarith [sq_nonneg ‖x - fit A x‖]

theorem fraction_range : fraction A x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),div_le_one_of_le₀ (explained_bound A x) (sq_nonneg _)⟩

theorem cauchy (z : V) : ⟪x,A z⟫_ℝ^2 ≤ explained A x * ‖A z‖^2 := by
  rw [fit_cross,sq]
  simpa only [real_inner_self_eq_norm_sq,explained] using
    real_inner_mul_inner_self_le (fit A x) (A z)

theorem no_prediction : explained A x = 0 ↔ ∀ z, ⟪x,A z⟫_ℝ = 0 := by
  constructor
  · intro h z
    have hh := cauchy A x z
    rw [h,zero_mul] at hh
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  · intro h
    obtain ⟨z,hz⟩ := fit_mem A x
    rw [← fit_inner,← hz,h]

theorem optimal_price (he : 0 < explained A x) (m : ℝ) :
    ∃ z, ⟪x,A z⟫_ℝ = m ∧ ‖A z‖^2 = m^2 / explained A x ∧
      ∀ y, ⟪x,A y⟫_ℝ = m → ‖A z‖^2 ≤ ‖A y‖^2 := by
  obtain ⟨z,hz⟩ := fit_mem A x
  let z' := (m / explained A x) • z
  have hv : ‖A z'‖^2 = m^2 / explained A x := by
    rw [show z' = _ from rfl,map_smul,hz,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      ← explained]
    field_simp
  refine ⟨z',?_,hv,fun y hy => ?_⟩
  · rw [show z' = _ from rfl,map_smul,hz,real_inner_smul_right,fit_inner,
      div_mul_cancel₀ _ he.ne']
  · rw [hv,← hy]
    exact (div_le_iff₀' he).mpr (cauchy A x y)

variable [FiniteDimensional ℝ V]

def covarianceVector := A.adjoint x

def gram := A.adjoint.comp A

theorem normal_solution : ∃ z, gram A z = covarianceVector A x := by
  obtain ⟨z,hz⟩ := fit_mem A x
  refine ⟨z,ext_inner_right ℝ fun y => ?_⟩
  rw [gram,LinearMap.comp_apply,covarianceVector,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_left,hz,fit_cross A x y]

theorem explained_eq {z : V} (hz : gram A z = covarianceVector A x) :
    explained A x = ⟪covarianceVector A x,z⟫_ℝ := by
  obtain ⟨y,hy⟩ := fit_mem A x
  rw [← fit_inner,← hy,← LinearMap.adjoint_inner_left]
  change ⟪covarianceVector A x,y⟫_ℝ = _
  conv_lhs => lhs; rw [← hz]
  rw [gram,LinearMap.comp_apply,LinearMap.adjoint_inner_left,hy,
    real_inner_comm,← fit_cross,covarianceVector,LinearMap.adjoint_inner_left]

theorem explained_inverse (U : V ≃ₗ[ℝ] V) (hu : U.toLinearMap = gram A) :
    fraction A x = ⟪covarianceVector A x,U.symm (covarianceVector A x)⟫_ℝ / ‖x‖^2 := by
  rw [fraction,explained_eq A x (z := U.symm (covarianceVector A x)) (by
    rw [← hu]; exact U.apply_symm_apply _)]

end RenewableSelfRevision.Multiplier

