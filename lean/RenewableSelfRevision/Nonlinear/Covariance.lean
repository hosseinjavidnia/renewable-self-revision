import RenewableSelfRevision.Nonlinear.Mass

/-! The inverse covariance on the stock projection. No inverse of the
joint stock and mark covariance is taken. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Finset
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ))

def dual : (κ → ℝ) →ₗ[ℝ] ((κ → ℝ) →L[ℝ] ℝ) where
  toFun z := ∑ i, z i • ContinuousLinearMap.proj i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' r x := by simp [smul_sum,mul_smul]

theorem dual_apply (z x : κ → ℝ) : dual z x = ∑ i, z i * x i := by
  simp [dual,ContinuousLinearMap.sum_apply]

def covariance : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun z := drift D (dual z)
  map_add' x y := by
    rw [map_add,drift,drift,drift,← map_add D]
    rfl
  map_smul' r x := by
    rw [map_smul,drift,drift,RingHom.id_apply,← map_smul D]
    rfl

theorem energy_drift (g : (κ → ℝ) →L[ℝ] ℝ) :
    (energy D g:ℝ) = g (drift D g) := by
  simp only [energy_real,drift_eval,sq]

theorem energy_zero (hs : Function.Surjective D) (g : (κ → ℝ) →L[ℝ] ℝ)
    (hg : (energy D g:ℝ) = 0) : g = 0 := by
  rw [energy_real] at hg
  have he (i : ι) : g (D (Pi.single i 1)) = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hg i (mem_univ i))
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := hs x
  have hz : z = ∑ i, z i • (Pi.single i 1 : ι → ℝ) := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]
  change g (D z) = 0
  rw [hz,map_sum,map_sum]
  exact sum_eq_zero fun _ _ => by rw [map_smul,map_smul,he,smul_zero]

theorem covariance_injective (hs : Function.Surjective D) :
    Function.Injective (covariance D) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change drift D (dual z) = 0 at hz
  have he := energy_zero D hs (dual z) (by rw [energy_drift,hz,map_zero])
  ext i
  have hv : dual z (Pi.single i 1) = 0 := by rw [he]; rfl
  simpa [dual_apply,Pi.single_apply] using hv

theorem inverse_exists (hs : Function.Surjective D) :
    ∃ A : (κ → ℝ) →L[ℝ] ((κ → ℝ) →L[ℝ] ℝ), ∀ m, drift D (A m) = m := by
  obtain ⟨R,hR⟩ := (covariance D).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (covariance_injective D hs)))
  refine ⟨LinearMap.toContinuousLinearMap (dual.comp R),fun m => ?_⟩
  exact congrArg (fun f : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) => f m) hR

theorem inverse_bound (hs : Function.Surjective D) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, ∃ g, drift D g = m ∧ (energy D g:ℝ) ≤ C*‖m‖^2 := by
  obtain ⟨A,hA⟩ := inverse_exists D hs
  refine ⟨‖A‖+1,by positivity,fun m => ⟨A m,hA m,?_⟩⟩
  rw [energy_drift,hA,sq,← mul_assoc]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((A m).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (norm_nonneg _))

end RenewableSelfRevision.Nonlinear
