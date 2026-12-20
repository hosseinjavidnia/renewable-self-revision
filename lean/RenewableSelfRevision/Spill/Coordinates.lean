import RenewableSelfRevision.Spill.Linear
import RenewableSelfRevision.Trace.Penalty
import RenewableSelfRevision.Multiplier.Driver
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
open scoped InnerProductSpace
open Multiplier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)

def port (j : κ) := (ContinuousLinearMap.proj j).comp X

def mix : EuclideanSpace ℝ κ →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun z := ∑ j, z j • port X j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum,smul_smul]

abbrev load := (coefficients L).comp (mix X)

theorem load_inner (g : E →L[ℝ] ℝ) (z : EuclideanSpace ℝ κ) :
    ⟪load X L z,coefficients L g⟫_ℝ = ∑ j, z j * X (Wiener.drift L g) j := by
  rw [load,LinearMap.comp_apply,coefficients_inner]
  simp [mix,ContinuousLinearMap.sum_apply,port]

theorem load_coord (g : E →L[ℝ] ℝ) (j : κ) :
    ⟪load X L (EuclideanSpace.single j 1),coefficients L g⟫_ℝ = X (Wiener.drift L g) j := by
  rw [load_inner]
  simp [EuclideanSpace.single_apply]

theorem coordinate_gram (z : EuclideanSpace ℝ κ) :
    ∀ j, (gram (load X L) z) j = X (Wiener.drift L (mix X z)) j := by
  intro j
  rw [←load_coord X L]
  change _ = ⟪load X L (EuclideanSpace.single j 1),load X L z⟫_ℝ
  rw [real_inner_comm,←gram_eval]
  simp [EuclideanSpace.inner_single_right]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

def spill (hd : Joint.Geometry G γ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j => -mean X G L hd (port X j)

include hd in
theorem spill_inner (z : EuclideanSpace ℝ κ) :
    ⟪spill X G L hd,z⟫_ℝ = -mean X G L hd (mix X z) := by
  simp [PiLp.inner_apply,spill,mix,map_sum,Finset.sum_neg_distrib]

include hd in
theorem supported : spill X G L hd ∈ support (load X L) := by
  rw [← (support (load X L)).orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro z hz
  have he := (Submodule.mem_orthogonal _ _).mp hz (gram (load X L) z)
    (show gram (load X L) z ∈ support (load X L) from ⟨z,rfl⟩)
  rw [gram_eval,real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at he
  have hu : X (Wiener.drift L (mix X z)) = 0 := by
    funext j
    rw [←coordinate_gram,gram,LinearMap.comp_apply,he,map_zero]
  rw [spill_inner,(orthogonal X G L hd _ hu).2,neg_zero]

end RenewableSelfRevision.Spill
