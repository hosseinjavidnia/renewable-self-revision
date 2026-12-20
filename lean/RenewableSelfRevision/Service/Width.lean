import RenewableSelfRevision.Service.Chi
import RenewableSelfRevision.LogConcave.Wiener

/-! A deterministic extra coordinate encodes a change of ceiling in an
ordinary mixed section. This makes the existing log-concavity theorem
applicable to the finite-horizon probability as a function of width. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov.Law MeasureTheory Coefficient LogConcave Upper Filter Topology
open scoped NNReal
variable {ι κ E : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (X : E →L[ℝ] (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
  {T : ℝ} {y : Unit → ℝ}

def widthUse : Unit ⊕ κ → E →L[ℝ] ℝ
  | .inl _ => 0
  | .inr j => (ContinuousLinearMap.proj j).comp X

def widths (κ : Type*) : Set (Unit ⊕ κ → ℝ) :=
  Set.Ici 0 ∩ ⋂ j : κ, {v | v (.inr j) + v (.inl ()) ≤ 1}

omit [Fintype κ] in
theorem width_mem (v : Unit ⊕ κ → ℝ) :
    v ∈ widths κ ↔ 0 ≤ v ∧ ∀ j, v (.inr j) + v (.inl ()) ≤ 1 := by
  simp [widths]

omit [Fintype κ] in
theorem width_closed : IsClosed (widths κ) :=
  isClosed_Ici.inter <| isClosed_iInter fun j =>
    isClosed_le ((continuous_apply (.inr j : Unit ⊕ κ)).add
      (continuous_apply (.inl () : Unit ⊕ κ))) continuous_const

omit [Fintype κ] in
theorem width_convex : Convex ℝ (widths κ) := by
  intro u hu v hv a b ha hb he
  rw [width_mem] at hu hv ⊢
  refine ⟨add_nonneg (smul_nonneg ha hu.1) (smul_nonneg hb hv.1),fun j => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hu.2 j) ha,mul_le_mul_of_nonneg_left (hv.2 j) hb]

omit [Fintype κ] in
theorem width_down : Downward (widths κ) := by
  intro u hu v hv h
  rw [width_mem] at hu ⊢
  exact ⟨hv,fun j => (add_le_add (h _) (h _)).trans (hu.2 j)⟩

omit [Fintype κ] in
theorem width_event (hy : 0 ≤ y ()) (hy' : y () < 1) :
    continuousEvent (uses (widthUse X)) (widths κ) T y =
      continuousEvent (uses (resources X)) (region (dilate (1-y ()) (box κ))) T 0 := by
  have hb : 0 < 1-y () := sub_pos.mpr hy'
  ext w
  have hz (t : ℝ) : mixedPath y (uses (widthUse X) w) t (.inl ()) = y () := by
    simp [mixedPath,uses,widthUse]
  have he (t : ℝ) (j : κ) : mixedPath y (uses (widthUse X) w) t (.inr j) =
      mixedPath 0 (uses (resources X) w) t (.inr j) := rfl
  constructor
  · intro h t ht
    obtain ⟨h0,h1⟩ := (width_mem _).mp (h t ht)
    refine ⟨fun j => mul_nonneg (inv_pos.mpr hb).le (h0 (.inr j)),fun j => ?_⟩
    have hu := h1 j
    rw [hz,he] at hu
    exact (inv_mul_le_iff₀ hb).mpr (by rw [mul_one]; exact le_sub_iff_add_le.mpr hu)
  · intro h t ht
    have hm := h t ht
    refine (width_mem _).mpr ⟨?_,fun j => ?_⟩
    · rintro (⟨⟩|j)
      · rw [Pi.zero_apply,hz]
        exact hy
      · rw [Pi.zero_apply,he]
        exact nonneg_of_mul_nonneg_right (hm.1 j) (inv_pos.mpr hb)
    · rw [hz,he]
      exact add_le_of_le_sub_right (by simpa using (inv_mul_le_iff₀ hb).mp (hm.2 j))

omit [Fintype κ] in
theorem width_mass (hy : 0 ≤ y ()) (hy' : y () < 1) :
    sectionMass (widthUse X) 0 L (widths κ) T y =
      fullMass X (dilate (1-y ()) (box κ)) L 0 T := by
  rw [fullMass,sectionSup,ciSup_unique,sectionMass,sectionMass,width_event X hy hy']
  rfl

end RenewableSelfRevision.Service
