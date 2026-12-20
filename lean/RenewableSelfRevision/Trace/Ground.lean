import RenewableSelfRevision.Trace.Penalty

/-! Equality with the unpriced minimum and the ground-state trace criterion. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Set Filter Topology
open scoped InnerProductSpace
variable {F ι V H : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (D : Data F ι) (L : (ι → ℝ) →ₗ[ℝ] V) (A : V →ₗ[ℝ] H)

def ground (g : F) := ∀ f, D.energy g ≤ D.energy f

omit [Fintype ι] in
theorem exists_ground : ∃ g, ground D g := by
  obtain ⟨f,_⟩ := D.interior
  obtain ⟨p,⟨g,_,hg,hp⟩,hm⟩ := (D.compact (D.energy f)).exists_isMinOn
    ⟨(D.trace f,D.energy f),f,rfl,le_rfl,le_rfl⟩ continuous_snd.continuousOn
  refine ⟨g,fun y => hg.trans ?_⟩
  rcases le_total (D.energy y) (D.energy f) with h|h
  · exact hm (show (D.trace y,D.energy y) ∈ _ from ⟨y,rfl,le_rfl,h⟩)
  · exact hp.trans h

omit [Fintype ι] in
theorem baseline {c : ℝ} (h : IsLeast (values D L A) c) {g : F} (hg : ground D g) :
    D.energy g ≤ c := by
  obtain ⟨f,hv,rfl⟩ := h.1
  exact (hg f).trans (le_add_of_nonneg_right (penalty_nonneg A ⟨_,hv⟩))

omit [Fintype ι] in
theorem equality {c : ℝ} (h : IsLeast (values D L A) c) {g : F} (hg : ground D g) :
    c = D.energy g ↔ ∃ f, ground D f ∧ L (D.trace f) = 0 := by
  constructor
  · intro hc
    obtain ⟨f,hv,hq⟩ := h.1
    have hh := hg f
    have hp := penalty_nonneg A ⟨_,hv⟩
    exact ⟨f,fun y => (by linarith : D.energy f ≤ D.energy g).trans (hg y),
      (penalty_zero A ⟨_,hv⟩).mp (by linarith)⟩
  · rintro ⟨f,hf,he⟩
    have hv : L (D.trace f) ∈ Multiplier.support A := he ▸ Submodule.zero_mem _
    have hl := h.2 (show _ ∈ values D L A from ⟨f,hv,rfl⟩)
    rw [(penalty_zero A ⟨_,hv⟩).mpr he,add_zero] at hl
    exact le_antisymm (hl.trans (hf g)) (baseline D L A h hg)

omit [Fintype ι] in
theorem no_extra {c : ℝ} (h : IsLeast (values D L A) c) {g : F} (hg : ground D g)
    (hu : ∀ f, ground D f → D.trace f = D.trace g) :
    c = D.energy g ↔ L (D.trace g) = 0 := by
  rw [equality D L A h hg]
  constructor
  · rintro ⟨f,hf,ht⟩
    rwa [← hu f hf]
  · exact fun ht => ⟨g,hg,ht⟩




end RenewableSelfRevision.Trace
