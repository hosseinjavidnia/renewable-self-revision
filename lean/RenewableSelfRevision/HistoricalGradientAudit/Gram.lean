import RenewableSelfRevision.HistoricalFormation.Rank
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Module Real Finset
open scoped RealInnerProductSpace
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] (J : E →L[ℝ] Y)

def gram : E →ₗ[ℝ] E := J.toLinearMap.adjoint.comp J.toLinearMap

theorem symmetric : (gram J).IsSymmetric := by
  intro u v
  rw [gram,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

def axes := (symmetric J).eigenvectorBasis rfl
def roots := (symmetric J).eigenvalues rfl
def magnitude (i : Fin (finrank ℝ E)) := √(roots J i)

theorem form (u : E) : ⟪u, gram J u⟫ = ‖J u‖^2 := by
  unfold gram
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rfl

theorem axis (i : Fin (finrank ℝ E)) : gram J (axes J i) = roots J i • axes J i := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using (symmetric J).apply_eigenvectorBasis rfl i

theorem root_eq (i : Fin (finrank ℝ E)) : roots J i = ‖J (axes J i)‖^2 := by
  rw [← form J,axis J,real_inner_smul_right,real_inner_self_eq_norm_sq,(axes J).norm_eq_one]
  ring

theorem mag_sq (i : Fin (finrank ℝ E)) : magnitude J i ^ 2 = roots J i := by
  exact sq_sqrt (by rw [root_eq]; positivity)

theorem expansion (u : E) :
    ‖J u‖ ^ 2 = ∑ i, magnitude J i ^ 2 * ((axes J).repr u i)^2 := by
  rw [← form J, ← (axes J).repr.inner_map_map, PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  have he : (axes J).repr (gram J u) i = roots J i * (axes J).repr u i := by
    rw [OrthonormalBasis.repr_apply_apply, ← symmetric J, axis J, real_inner_smul_left,
        OrthonormalBasis.repr_apply_apply]
  rw [he,mag_sq, RCLike.inner_apply]
  simp
  ring

theorem mass (u : E) : ‖u‖^2 = ∑ i, ((axes J).repr u i)^2 := by
  simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq ((axes J).repr u)

def band (r : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (axes J '' {i | r < magnitude J i})

variable {u : E} {r : ℝ} {i : Fin (finrank ℝ E)}

theorem smallCoeff (hu : u ∈ band J r) (hi : magnitude J i ≤ r) :
    (axes J).repr u i = 0 := by
  unfold band at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    have hij : i ≠ j := by rintro rfl; exact hi.not_gt hj
    rw [OrthonormalBasis.repr_apply_apply]
    exact (axes J).orthonormal.2 hij
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

theorem largeCoeff (hu : u ∈ (band J r)ᗮ) (hi : r < magnitude J i) :
    (axes J).repr u i = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  apply (Submodule.mem_orthogonal _ _).mp hu
  exact Submodule.subset_span ⟨i,hi,rfl⟩

theorem small (hr : 0 ≤ r) (hu : u ∈ (band J r)ᗮ) : ‖J u‖ ≤ r*‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [expansion J,mul_pow,mass J u,mul_sum]
  apply sum_le_sum
  intro i _
  rcases le_or_gt (magnitude J i) r with hi|hi
  · have hn : 0 ≤ magnitude J i := sqrt_nonneg _
    gcongr
  rw [largeCoeff J hu hi]
  simp

theorem large (hr : 0 ≤ r) (hu : u ∈ band J r) (hne : u ≠ 0) : r*‖u‖ < ‖J u‖ := by
  have he : ∃ i, (axes J).repr u i ≠ 0 := by
    by_contra! h
    apply hne
    apply (axes J).repr.injective
    rw [map_zero]
    exact PiLp.ext h
  have aux (i : Fin (finrank ℝ E)) (hi : (axes J).repr u i ≠ 0) :
      r^2*((axes J).repr u i)^2 < magnitude J i^2*((axes J).repr u i)^2 := by
    have hg : r < magnitude J i := lt_of_not_ge (fun h => hi (smallCoeff J hu h))
    exact mul_lt_mul_of_pos_right (by gcongr) (sq_pos_of_ne_zero hi)
  by_contra! h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).not_gt
  rw [expansion J,mul_pow,mass J u,mul_sum]
  refine sum_lt_sum (fun i _ => ?_) ?_
  · by_cases hi : (axes J).repr u i = 0
    · simp [hi]
    exact (aux i hi).le
  obtain ⟨i,hi⟩ := he
  exact ⟨i,mem_univ _,aux i hi⟩

theorem nullspace : (band J 0)ᗮ = LinearMap.ker J.toLinearMap := by
  apply le_antisymm
  · intro x hx
    have h := small J le_rfl hx
    rw [zero_mul, norm_le_zero_iff] at h
    exact h
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  unfold band at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj,rfl⟩ := hy
    change 0 < magnitude J j at hj
    have key : roots J j * ⟪axes J j,x⟫ = 0 := by
      rw [← real_inner_smul_left, ← axis,gram,LinearMap.comp_apply,
          LinearMap.adjoint_inner_left,show J.toLinearMap x = 0 from hx,inner_zero_right]
    rw [← mag_sq] at key
    exact (mul_eq_zero.mp key).resolve_left (by positivity)
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left,hy,hz,add_zero]
  | smul a y _ hy => rw [real_inner_smul_left,hy,mul_zero]

theorem rank : finrank ℝ (band J 0) = finrank ℝ (LinearMap.range J.toLinearMap) := by
  have h := (band J 0).finrank_add_finrank_orthogonal
  rw [nullspace] at h
  exact Nat.add_right_cancel (h.trans J.toLinearMap.finrank_range_add_finrank_ker.symm)

end RenewableSelfRevision.HistoricalGradientAudit
