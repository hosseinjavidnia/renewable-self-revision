import RenewableSelfRevision.LogConcave.Tilt

/-!
# Decreasing Gaussian meshes

The only mesh law input is the representation of each finite weighted mass as a
finite Gaussian integral. Mesh dimensions, drivers, and affine starts may vary.
-/

namespace RenewableSelfRevision.LogConcave
open Set Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

theorem weighted_event_limit {A : ℕ → Set Ω} (ha : Antitone A)
    (hm : ∀ n, MeasurableSet (A n)) (hw : Integrable w μ) :
    Tendsto (fun n => ∫ ω, (A n).indicator w ω ∂μ) atTop
      (𝓝 (∫ ω, (⋂ n, A n).indicator w ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => ‖w ω‖)
    (fun n => (hw.indicator (hm n)).aestronglyMeasurable) hw.norm
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · by_cases h : ω ∈ A n
    · simp [h]
    · simp [h]
  · by_cases h : ω ∈ ⋂ n, A n
    · have he (n : ℕ) := mem_iInter.mp h n
      simp [h, he]
    · rw [Set.indicator_of_notMem h]
      rw [mem_iInter] at h
      push_neg at h
      obtain ⟨k, hk⟩ := h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (Set.indicator_of_notMem (fun ha' => hk (ha hn ha')) w).symm

theorem weighted_event_mono {A B : Set Ω} (h : A ⊆ B)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hw : Integrable w μ) (hnn : ∀ ω, 0 ≤ w ω) :
    (∫ ω, A.indicator w ω ∂μ) ≤ ∫ ω, B.indicator w ω ∂μ := by
  refine integral_mono (hw.indicator ha) (hw.indicator hb) (fun ω => ?_)
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (h hω)]
  · rw [Set.indicator_of_notMem hω]
    exact Set.indicator_nonneg (fun _ _ => hnn _) _

section Starts

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {D : Set Y}

/-- Each mesh uses a translated closed convex set, linearly priced finite scalar
Gaussian drivers, and arbitrary directions. Positivity is only assumed for the limiting
event on the selected set of starts. -/
theorem decreasing_gaussian_log_concave
    (hw : Integrable w μ) (hnn : ∀ ω, 0 ≤ w ω)
    (hD : Convex ℝ D) (A : ℕ → Y → Set Ω)
    (ha : ∀ y ∈ D, Antitone fun n => A n y)
    (hm : ∀ n, ∀ y ∈ D, MeasurableSet (A n y))
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (G : ∀ n, Set (E n)) (hne : ∀ n, (G n).Nonempty)
    (hG : ∀ n, Convex ℝ (G n)) (hc : ∀ n, IsClosed (G n))
    (vs : ∀ n, List (ℝ × E n)) (L : ∀ n, Y →ₗ[ℝ] E n) (d : ∀ n, E n)
    (hrep : ∀ n, ∀ y ∈ D, (∫ ω, (A n y).indicator w ω ∂μ) =
      tiltedMesh (G n) (vs n) (L n y + d n))
    (hpos : ∀ y ∈ D, 0 < ∫ ω, (⋂ n, A n y).indicator w ω ∂μ) :
    ConcaveOn ℝ D fun y => Real.log (∫ ω, (⋂ n, A n y).indicator w ω ∂μ) := by
  refine log_concave_limit hD (f := fun n y => ∫ ω, (A n y).indicator w ω ∂μ)
    (fun n => ?_) hpos (fun y hy => weighted_event_limit (ha y hy) (fun n => hm n y hy) hw)
  have hp (y : Y) (hy : y ∈ D) : 0 < tiltedMesh (G n) (vs n) (L n y + d n) := by
    rw [← hrep n y hy]
    exact (hpos y hy).trans_le (weighted_event_mono (iInter_subset (fun j => A j y) n)
      (MeasurableSet.iInter fun k => hm k y hy) (hm n y hy) hw hnn)
  have hg := tilted_mesh_log_concave (hne n) (hG n) (hc n) (vs n) (L n) (d n) hD hp
  refine ⟨hD, ?_⟩
  intro x hx y hy a b hα hβ hab
  dsimp only
  rw [hrep n x hx, hrep n y hy, hrep n _ (hD hx hy hα hβ hab)]
  exact hg.2 hx hy hα hβ hab

end Starts

end RenewableSelfRevision.LogConcave
