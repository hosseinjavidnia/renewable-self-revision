import RenewableSelfRevision.HistoricalFieldPaths.Delayed

/-! Conditional tests on a finite observation window. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Future
open Sample HistoricalFieldClosure.Stopping
open scoped NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
variable {τ : Ω E → ℝ} {A : Set (Ω E)}

variable [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]

theorem path_meas (ht : Measurable τ) : Measurable (path τ) :=
  measurable_pi_iff.mpr fun u => Sample.sample_meas.comp (measurable_id.prodMk (ht.add_const (u:ℝ)))

theorem seen (hp : ∀ z, 0 ≤ τ z) (ha : AtTime (filtration E) τ A)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ≥0) {B : Set E} (hb : MeasurableSet B) :
    MeasurableSet[filtration E t]
      ((A ∩ {z | τ z+u ≤ t}) ∩ {z | path τ z u ∈ B}) := by
  let L := A ∩ {z | τ z+u ≤ t}
  have hh := delay hp ha u
  have hm := hh t ht
  have hg := cap (fun z => add_nonneg (hp z) u.coe_nonneg) hh ht
  have he (z) : L.indicator (fun z => τ z+u) z ∈ Icc 0 t := by
    by_cases hz : z ∈ L
    · rw [indicator_of_mem hz]
      exact ⟨add_nonneg (hp z) u.coe_nonneg,hz.2⟩
    rw [indicator_of_notMem hz]
    exact ⟨le_rfl,ht⟩
  have h := hm.inter (past_sample ht hg he hb)
  suffices heq : L ∩ {z | path τ z u ∈ B} =
      L ∩ {z | Sample.X z (L.indicator (fun z => τ z+u) z) ∈ B} by
    change MeasurableSet[filtration E t] (L ∩ {z | path τ z u ∈ B})
    rw [heq]
    exact h
  ext z
  simp only [mem_inter_iff,mem_setOf_eq,path]
  by_cases hz : z ∈ L
  · rw [indicator_of_mem hz]
  simp [hz]

theorem at_end (hp : ∀ z, 0 ≤ τ z) (ha : AtTime (filtration E) τ A)
    (s : Finset ℝ≥0) (B : ℝ≥0 → Set E) (hb : ∀ u, MeasurableSet (B u))
    (v : ℝ≥0) (hv : ∀ u ∈ s, u ≤ v) :
    AtTime (filtration E) (fun z => τ z+v) (tests τ A s B) := by
  induction s using Finset.induction_on with
  | empty => simpa [tests] using delay hp ha v
  | @insert u s hu ih =>
    intro t ht
    have hu' := hv u (Finset.mem_insert_self _ _)
    have h := ih (fun a h => hv a (Finset.mem_insert_of_mem h)) t ht
    by_cases hut : (u:ℝ) ≤ t
    · have he : tests τ A (insert u s) B ∩ {z | τ z+v ≤ t} =
          (tests τ A s B ∩ {z | τ z+v ≤ t}) ∩
            ((A ∩ {z | τ z+u ≤ t}) ∩ {z | path τ z u ∈ B u}) := by
        ext z
        simp only [tests,Finset.coe_insert,insert_pi,mem_inter_iff,mem_preimage,
          Function.eval,mem_setOf_eq]
        have hl := add_le_add_right (show (u:ℝ) ≤ v from hu') (τ z)
        grind
      rw [he]
      exact h.inter (seen hp ha ht u (hb _))
    have he : {z | τ z+v ≤ t} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hut ((show (u:ℝ) ≤ v from hu').trans ((le_add_of_nonneg_left (hp z)).trans hz))
    rw [he,inter_empty]
    exact @MeasurableSet.empty _ (filtration E t)

end Future

end RenewableSelfRevision.HistoricalFieldPaths
