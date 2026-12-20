import RenewableSelfRevision.Coefficient.Available
import RenewableSelfRevision.Coefficient.Reflection

/-!
# Quantitative estimates for a perturbed closing chord
-/
namespace RenewableSelfRevision.Coefficient

open LinearMap
open scoped InnerProductSpace

section Price

variable {W I F V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
  {X : W →ₗ[ℝ] (I → ℝ)} {Y : W →ₗ[ℝ] (F → ℝ)} {Z : W →ₗ[ℝ] V}

/-- One bounded family of chords works for every price magnitude, including zero.
The log weight gain survives any suffix mark error at most one half. -/
theorem priced_closing_chords (h : IsSupportSplit X Y Z) (R M : ℝ) :
    ∃ C : ℝ, ∀ x ∈ range X, ‖x‖ ≤ M → ∀ z ∈ (N₀ X Z)ᗮ,
      ∃ w, X w = x ∧ (∀ j, Y w j < -R) ∧ ‖w‖ ≤ C ∧
        ∀ v, ‖v - Z w‖ ≤ 1 / 2 → ‖z‖ / 2 ≤ ⟪z, v⟫_ℝ := by
  obtain ⟨C, hC⟩ := closing_displacements h R (max M 1)
  refine ⟨C, fun x hx hxM z hz => ?_⟩
  let e := ‖z‖⁻¹ • z
  have he : e ∈ (N₀ X Z)ᗮ := Submodule.smul_mem _ _ hz
  have he1 : ‖e‖ ≤ 1 := by
    by_cases h0 : z = 0
    · simp [e, h0]
    · simp [e, norm_smul, h0]
  have hze : ⟪z, e⟫_ℝ = ‖z‖ := by
    by_cases h0 : z = 0
    · simp [h0]
    · rw [show e = ‖z‖⁻¹ • z from rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),
        one_mul]
  obtain ⟨w, hw, hwz, hwy, hwc⟩ := hC x hx (hxM.trans (le_max_left _ _)) e he
    (he1.trans (le_max_right _ _))
  have hi : ⟪z, Z w⟫_ℝ = ‖z‖ := by
    have hu := (N₀ X Z)ᗮ.inner_starProjection_left_eq_right z (Z w)
    rw [Submodule.starProjection_eq_self_iff.mpr hz, hwz, hze] at hu
    exact hu
  refine ⟨w, hw, hwy, hwc, fun v hv => ?_⟩
  have hbound := (abs_real_inner_le_norm z (v - Z w)).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [inner_sub_right, hi] at hbound
  linarith [(abs_le.mp hbound).1]

end Price

section Chords

variable {x a b l t δ : ℝ} {D : Set ℝ}

/-- The recorded net endpoints and all prefixes of a perturbed suffix stay in a
δ-tube about the drain. Reflection then costs at most 2δ in extra deficit. -/
theorem reflected_chord_tube (hx : 0 ≤ x) (hl : l ≤ -x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hδ : 0 ≤ δ) (hD : BddBelow D) (ha : |a - t * l| ≤ δ)
    (hp : ∀ r ∈ D, ∃ s ∈ Set.Icc (0 : ℝ) t, |r - s * l| ≤ δ) :
    reflected x a D ≤ (1 - t) * x + 2 * δ := by
  let B := (fun s : ℝ => s * l) '' Set.Icc 0 t
  have hB : BddBelow B := by
    refine ⟨t * l, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonpos_right hs.2 (by linarith)
  have he := reflected_stability hD hB (le_refl (0 : ℝ)) hδ
    (x := x) (y := x) (a := a) (d := t * l) (by simp) (by linarith [(abs_le.mp ha).2])
    (by
      intro r hr
      obtain ⟨s, hs, hsr⟩ := hp r hr
      exact ⟨s * l, ⟨s, hs, rfl⟩, by linarith [(abs_le.mp hsr).1]⟩)
  rw [add_zero] at he
  exact he.trans (add_le_add_right (reflected_drain_chord hx hl ht ht') _)

theorem reflected_chord_endpoint (hx : 0 ≤ x) (hl : l ≤ -x)
    (hδ : 0 ≤ δ) (hD : BddBelow D) (ha : |a - l| ≤ δ)
    (hp : ∀ r ∈ D, ∃ s ∈ Set.Icc (0 : ℝ) 1, |r - s * l| ≤ δ) :
    reflected x a D ≤ 2 * δ := by
  simpa using reflected_chord_tube hx hl zero_le_one le_rfl hδ hD
    (a := a) (by simpa using ha) hp

/-- On a forced coordinate, perturbing a chord between two interior points retains
the lower margin and gives the required interpolation upper bound. -/
theorem forced_chord_tube (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : b ≤ x) (hy : b ≤ l) (ha : |a - t * (l - x)| ≤ δ) :
    b - δ ≤ x + a ∧ x + a ≤ (1 - t) * x + t * l + δ := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hy ht
  constructor <;> linarith

end Chords


section Vector

variable {I : Type*} {G : Set (I → ℝ)} {x y w : I → ℝ} {δ ε t : ℝ}

/-- Assemble the forced and free coordinate estimates into the common region test. -/
theorem WithinMargin.perturbed_interpolation
    (hx : WithinMargin G δ x) (hy : WithinMargin G δ y) (hG : Convex ℝ G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : ∀ i, w i ≤ (1 - t) * x i + t * y i + ε) :
    WithinMargin G (δ + ε) w := by
  let z (i : I) := (1 - t) * x i + t * y i
  have hz : WithinMargin G δ z := hx.interpolate hy hG ht ht' (fun _ => le_rfl)
  exact hz.of_le_add hw

end Vector

end RenewableSelfRevision.Coefficient
