import RenewableSelfRevision.NonlinearBlock.Law
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Identify the original two strict covariance tests precisely. The
Schur quadratic form at z is V[z,z] − (Cz)ᵀ S⁻¹(Cz). We write the
inverse by its defining equation S f = Cz. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical InnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}


open Coefficient
variable [DecidableEq ι] [FiniteDimensional ℝ V]
  (L : (ι → ℝ) →L[ℝ] E) (P : E →L[ℝ] V)

def positiveStock (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) :=
  ∀ f : (κ → ℝ) →L[ℝ] ℝ, f ≠ 0 → 0 < (energy D f : ℝ)

def positiveResidual :=
  ∀ z ≠ (0:V), ∀ f : (κ → ℝ) →L[ℝ] ℝ,
    drift (X.comp L) f = X (drift L (priceMap P z)) →
    f (X (drift L (priceMap P z))) < (energy L (priceMap P z) : ℝ)

theorem stock_iff (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
    positiveStock D ↔ Function.Surjective D := by
  constructor
  · intro h x
    change x ∈ LinearMap.range D.toLinearMap
    by_contra hn
    obtain ⟨f,hf,he⟩ := (LinearMap.range D.toLinearMap).exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hu (u : ι → ℝ) : f (D u) = 0 := by
      rw [← Submodule.mem_bot ℝ,← he]
      exact ⟨_,⟨u,rfl⟩,rfl⟩
    have hp := h f.toContinuousLinearMap (fun he => hf (congrArg (fun g : (κ → ℝ) →L[ℝ] ℝ => g x) he))
    rw [energy_real] at hp
    simp [hu] at hp
  · intro hs f hf
    exact lt_of_le_of_ne (by positivity) fun h => hf (energy_zero D hs f h.symm)

theorem rank_iff :
    positiveStock (X.comp L) ∧ positiveResidual X L P ↔
      Function.Surjective (fun u => (X (L u),P (L u))) := by
  rw [stock_iff]
  constructor
  · rintro ⟨hs,hr⟩ x
    let D := ((X.comp L).prod (P.comp L)).toLinearMap
    change x ∈ LinearMap.range D
    by_contra hn
    obtain ⟨f,hf,he⟩ := (LinearMap.range D).exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hu (u : ι → ℝ) : f (X (L u),P (L u)) = 0 := by
      rw [← Submodule.mem_bot ℝ,← he]
      exact ⟨_,⟨u,rfl⟩,rfl⟩
    let g := -(f.comp (LinearMap.inl ℝ (κ → ℝ) V)).toContinuousLinearMap
    let h := (f.comp (LinearMap.inr ℝ (κ → ℝ) V)).toContinuousLinearMap
    let z := (InnerProductSpace.toDual ℝ V).symm h
    have hf' (v : (κ → ℝ) × V) : f v = ⟪z,v.2⟫_ℝ - g v.1 := by
      rw [show ⟪z,v.2⟫_ℝ = h v.2 from InnerProductSpace.toDual_symm_apply]
      change _ = f (0,v.2) - -f (v.1,0)
      rw [sub_neg_eq_add,← map_add]
      simp
    have hv (u : ι → ℝ) : priceMap P z (L u) = g (X (L u)) :=
      sub_eq_zero.mp ((hf' _).symm.trans (hu u))
    have hz : z ≠ 0 := by
      rintro hz
      obtain ⟨u,hu'⟩ := hs x.1
      apply hf
      rw [hf',hz,inner_zero_left]
      change X (L u) = x.1 at hu'
      rw [← hu',← hv,hz,map_zero,ContinuousLinearMap.zero_apply,sub_zero]
    have hd : drift (X.comp L) g = X (drift L (priceMap P z)) := by
      simp only [drift,ContinuousLinearMap.comp_apply,hv]
    have hp := hr z hz g hd
    rw [← hd,← energy_drift,energy_real,energy_real] at hp
    simp only [hv,ContinuousLinearMap.comp_apply,lt_self_iff_false] at hp
  · intro hj
    obtain ⟨hs,hr⟩ := joint_rank L X P hj
    refine ⟨hs,fun z hz f hf => ?_⟩
    rw [← hf,← energy_drift]
    exact residual_pos L X _ hr hz f hf

end RenewableSelfRevision.NonlinearBlock
