import RenewableSelfRevision.Nonlinear.Minimum
import RenewableSelfRevision.Coefficient.Equality

/-! The two optimization formulas and a sufficient joint rank condition
for the inner-product prices used for vector-valued currents. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Filter Topology
open scoped NNReal Classical InnerProductSpace
variable {κ ι E V : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedAddCommGroup V]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem joint_rank [InnerProductSpace ℝ E] [InnerProductSpace ℝ V]
    (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ)) (H : E →L[ℝ] V)
    (hj : Function.Surjective (fun u => (X (L u),H (L u)))) :
    Function.Surjective (X.comp L) ∧ ResidualRank L X (Coefficient.priceMap H) := by
  constructor
  · intro y
    obtain ⟨u,hu⟩ := hj (y,0)
    exact ⟨u,congrArg Prod.fst hu⟩
  refine independent_of_factor _ _ _ H hj fun z hz => ⟨z,fun x hx => ?_⟩
  change ⟪z,H x⟫_ℝ ≠ 0
  rw [hx]
  exact inner_self_ne_zero.mpr hz

variable [NormedSpace ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ))
  (P : V →ₗ[ℝ] (E →L[ℝ] ℝ)) (hs : Function.Surjective (X.comp L))
  (hr : ResidualRank L X P) (hb : LipschitzWith K b) (ho : Ordered b) (hg : Domain G)
include hs hr hb ho hg

theorem formula :
    IsGreatest (range fun z => loss (X.comp L) (plus b (X (drift L (P z)))) G -
        (energy L (P z):ℝ)/2) (-minRate L X b G P) := by
  obtain ⟨⟨z,hz⟩,hl⟩ := minimum L X P hs hr hb ho hg
  constructor
  · refine ⟨z,?_⟩
    rw [← hz,pressure_identity L X hs hb ho hg,neg_sub]
  rintro _ ⟨v,rfl⟩
  have he := hl v
  rw [pressure_identity L X hs hb ho hg] at he
  linarith

end RenewableSelfRevision.Nonlinear
