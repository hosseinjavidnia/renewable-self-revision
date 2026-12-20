import RenewableSelfRevision.TraceWalk.Physical
import RenewableSelfRevision.Upper.Dilate

/-! Window comparison in a smaller region, uniformly in time and price. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {G x T} {γ : ℝ} (hg : Joint.Geometry G γ)

include hg

theorem ae_tilted_limit (hv : ∀ i, 0 < v i) (hD : Diagonal v D) (ht : 0 ≤ T) :
    ∀ᵐ x ∂volume.restrict G, Tendsto (fun B => mass v m G B (horizon T B) x)
      atTop (𝓝 (tilted D v m G (T/clock v) x)) := by
  have ha : ∀ᵐ x ∂volume.restrict G, x ∉ frontier G := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using hg.convex.addHaar_frontier (volume : Measure (ι → ℝ))
  filter_upwards [ha,ae_restrict_mem hg.compact.isClosed.measurableSet] with x hf hx
  have hi : x ∈ interior G := by
    by_contra h
    exact hf ⟨subset_closure hx,h⟩
  exact mass_limit D v m hv hD hg ht (hg.nn _ hx) (room_of_interior hi)

omit [Fintype ι] in
theorem smaller {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : ∀ i, x i ≤ (1-a)*γ) :
    Wiener.reflectedEvent T (Upper.dilate a G) 0 ⊆ Wiener.reflectedEvent T G x := by
  intro w hw t
  have hh := hw t
  rw [Upper.dilate_image ha] at hh
  obtain ⟨y,hy,he⟩ := hh
  refine hg.down _ (hg.convex hy hg.box ha.le (sub_nonneg.mpr ha'.le) (by ring))
    _ (reflection_nn x T w t) (fun i => ?_)
  change a • y = _ at he
  rw [he]
  have hb := Wiener.prefix_bounded w t i
  have hr := reflected_bounds hb 0 (w t i)
  apply (reflected_le_iff hb).mpr
  change x i + w t i ≤ reflected 0 (w t i) (Set.range (fun s : Set.Iic t => w s.val i)) + (1-a)*γ ∧ _
  refine ⟨by linarith only [hx i,hr.1],fun r h => ?_⟩
  exact (hr.2 r h).trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr ha'.le) hg.pos.le))

omit [DecidableEq κ] in
theorem tilted_smaller {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : ∀ i, x i ≤ (1-a)*γ) :
    tilted D v m (Upper.dilate a G) T 0 ≤ tilted D v m G T x := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact measureReal_mono (Set.preimage_mono (smaller hg ha ha' hx))

omit [DecidableEq κ] in
theorem small_starts {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ δ > 0, ∀ T x, 0 ≤ x → (∀ i, x i ≤ δ) →
      tilted D v m (Upper.dilate a G) T 0 ≤ tilted D v m G T x :=
  ⟨(1-a)*γ,mul_pos (sub_pos.mpr ha') hg.pos,fun _ _ _ hx => tilted_smaller D v m hg ha ha' hx⟩




end RenewableSelfRevision.TraceWalk
