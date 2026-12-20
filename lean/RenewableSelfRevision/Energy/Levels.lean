import RenewableSelfRevision.Energy.Form
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {v : ι → ℝ}

theorem compact_levels (hG : IsCompact G) (ho : G ⊆ quadrant ι)
    (hv : ∀ i, 0 < v i) (K : ℝ) :
    IsCompact {p : (ι → ℝ) × ℝ |
      ∃ f : Trial G, surface f = p.1 ∧ cost v f ≤ p.2 ∧ p.2 ≤ K} := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hs
  have he := le_principal_iff.mp hs
  have hh : ∀ᶠ p in (l : Filter ((ι → ℝ) × ℝ)), ∃ f : Trial G,
      surface f = p.1 ∧ cost v f ≤ p.2 ∧ p.2 ≤ K := he
  obtain ⟨_,u,_⟩ := hh.exists
  letI : Nonempty (Trial G) := ⟨u⟩
  let A (p : (ι → ℝ) × ℝ) (f : Trial G) := surface f = p.1 ∧ cost v f ≤ p.2 ∧ p.2 ≤ K
  choose! g hg using fun p => (show (∃ f, A p f) → ∃ f, A p f from id)
  have he' : ∀ᶠ p in (l : Filter ((ι → ℝ) × ℝ)), A p (g p) := hh.mono fun p h => hg p h
  obtain ⟨f,_,ht,hf⟩ := trial_limit hG ho hv l g
    (he'.mono fun _ h => h.2.1.trans h.2.2)
  have hi : ∀ᶠ p in (l : Filter ((ι → ℝ) × ℝ)), p.2 ∈ Icc 0 K :=
    he'.mono fun _ h => ⟨(energy_nn hv _).trans h.2.1,h.2.2⟩
  obtain ⟨c,hc,hl⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map Prod.snd)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map]; exact hi)
  have hl' : Tendsto Prod.snd (l : Filter ((ι → ℝ) × ℝ)) (𝓝 c) := by rwa [Ultrafilter.coe_map] at hl
  have ht' : Tendsto Prod.fst (l : Filter ((ι → ℝ) × ℝ)) (𝓝 (surface f)) := ht.congr' (he'.mono fun _ h => h.1)
  exact ⟨(surface f,c),⟨f,rfl,hf _ c hl' (he'.mono fun _ h => h.2.1),hc.2⟩,
    show Tendsto id (l : Filter ((ι → ℝ) × ℝ)) (𝓝 (surface f,c)) from ht'.prodMk_nhds hl'⟩

end RenewableSelfRevision.Energy
