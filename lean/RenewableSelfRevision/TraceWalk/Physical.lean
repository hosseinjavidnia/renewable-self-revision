import RenewableSelfRevision.TraceWalk.Transfer
import Mathlib.Analysis.Convex.Measure

/-! Synchronized time change, explicit exponential factor, and fixed
window upper and lower bounds for every diagonal Brownian representation. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)

def survival :=
  (Wiener.window D T).real (Wiener.translate T m ⁻¹' Wiener.reflectedEvent T G x)

def factor := (∑ i, m i ^ 2 / v i) / 2

def tilted := Real.exp (T * factor v m) * survival D m G T x

omit [DecidableEq κ] in
theorem tilted_zero :
    tilted D v 0 G T x = (Wiener.window D T).real (Wiener.reflectedEvent T G x) := by
  have he : Wiener.translate T (0 : ι → ℝ) = id := by
    ext w t i
    simp [Wiener.translate,Wiener.line,Wiener.restrictPath]
  simp [tilted,factor,survival,he]

variable {G T x} {γ : ℝ} (hv : ∀ i, 0 < v i) (hD : Diagonal v D)
  (hg : Joint.Geometry G γ) (ht : 0 ≤ T)
include hv hD hg ht

theorem target_eq :
    target v m G hv ht x = tilted D v m G T x := by
  rw [target,Wiener.weighted_reflection _ _ _ _ hg.compact.isClosed,walk_drift,walk_energy,
    tilted,factor,← mul_div_assoc,survival]
  rw [same_window v (noise v hv) D (walk_diagonal v hv) hD]

theorem upper_mass (hx : 0 ≤ x) {r : ℝ}
    (hr : tilted D v m G (T/clock v) x < r) :
    ∀ᶠ B in atTop, ∀ y, x ≤ y → mass v m G B (horizon T B) y < r := by
  have ht' := div_nonneg ht (clock_pos v hv).le
  rw [← target_eq D v m hv hD hg ht'] at hr
  have h := upper_uniform v m hv ht' hg hx hr
  simp_rw [scale_horizon v _ hv] at h
  exact h

theorem lower_mass (hx : 0 ≤ x) (hi : Room G x) {r : ℝ}
    (hr : r < tilted D v m G (T/clock v) x) :
    ∃ d > 0, ∀ᶠ B in atTop, ∀ y, 0 ≤ y → (∀ i, y i ≤ x i + d) →
      r < mass v m G B (horizon T B) y := by
  have ht' := div_nonneg ht (clock_pos v hv).le
  rw [← target_eq D v m hv hD hg ht'] at hr
  have h := lower_uniform v m hv ht' hg hx hi hr
  simp_rw [scale_horizon v _ hv] at h
  exact h

theorem mass_limit (hx : 0 ≤ x) (hi : Room G x) :
    Tendsto (fun B => mass v m G B (horizon T B) x)
      atTop (𝓝 (tilted D v m G (T/clock v) x)) := by
  have ht' := div_nonneg ht (clock_pos v hv).le
  rw [← target_eq D v m hv hD hg ht']
  have h := converge v m hv ht' hg hx hi
  simp_rw [scale_horizon v _ hv] at h
  exact h

theorem ae_mass_limit :
    ∀ᵐ x ∂volume.restrict G, Tendsto (fun B => mass v 0 G B (horizon T B) x)
      atTop (𝓝 ((Wiener.window D (T/clock v)).real
        (Wiener.reflectedEvent (T/clock v) G x))) := by
  have ha : ∀ᵐ x ∂volume.restrict G, x ∉ frontier G := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using hg.convex.addHaar_frontier (volume : Measure (ι → ℝ))
  filter_upwards [ha,ae_restrict_mem hg.compact.isClosed.measurableSet] with x hf hx
  have hi : x ∈ interior G := by
    by_contra h
    exact hf ⟨subset_closure hx,h⟩
  rw [← tilted_zero D v]
  exact mass_limit D v 0 hv hD hg ht (hg.nn _ hx) (room_of_interior hi)






end RenewableSelfRevision.TraceWalk
