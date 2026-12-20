import RenewableSelfRevision.HistoricalFieldPaths.Physical

/-! Clopen targets. Only the finite part of an entrance time is used. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Hit
open Sample HistoricalFieldClosure.Stopping
variable {E : Type*} [TopologicalSpace E] (B : Set E)

def times (z : ℕ → Memory E) := {u : ℝ | 0 ≤ u ∧ X z u ∈ B}
def τ (z : ℕ → Memory E) := sInf (times B z)
def occurs := {z | (times B z).Nonempty}
def byTime (t : ℝ) := occurs B ∩ {z | τ B z ≤ t}

theorem bounded (z : ℕ → Memory E) : BddBelow (times B z) := ⟨0,fun _ hu => hu.1⟩

theorem nonneg (z : ℕ → Memory E) : 0 ≤ τ B z := by
  rcases (times B z).eq_empty_or_nonempty with h|h
  · rw [τ,h,Real.sInf_empty]
  exact le_csInf h (fun _ hu => hu.1)

theorem attained (hb : IsClosed B) {z : ℕ → Memory E} (hz : z ∈ occurs B) :
    X z (τ B z) ∈ B := by
  refine hb.mem_of_frequently_of_tendsto ?_ (Sample.right z _ (nonneg B z)).tendsto
  intro hn
  obtain ⟨u,hu,he⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn
  obtain ⟨v,hv,hv'⟩ := exists_lt_of_csInf_lt (show (times B z).Nonempty from hz) hu
  exact he (show v ∈ Ico _ _ from ⟨csInf_le (bounded B z) hv,hv'⟩) hv.2

theorem known {z : ℕ → Memory E} {t u : ℝ} (hu : 0 ≤ u) (ht : u ≤ t)
    (hz : X z u ∈ B) : z ∈ byTime B t :=
  ⟨⟨u,hu,hz⟩,(csInf_le (bounded B z) (show u ∈ times B z from ⟨hu,hz⟩)).trans ht⟩

theorem witness (hb : IsClopen B) {z : ℕ → Memory E} {t : ℝ}
    (hz : z ∈ byTime B t) :
    X z t ∈ B ∨ ∃ n k, atGrid n k ≤ t ∧ X z (atGrid n k) ∈ B := by
  have he := attained B hb.isClosed hz.1
  rcases (show τ B z ≤ t from hz.2).eq_or_lt with h|h
  · exact Or.inl (h ▸ he)
  have ht : Tendsto (fun n => upper n (τ B z)) atTop (𝓝[≥] (τ B z)) := by
    simpa using upper_right (nonneg B z) 0
  have hm := (Sample.right z _ (nonneg B z)).tendsto.comp ht
  obtain ⟨n,hn,hw⟩ := (((tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds h)).and
    (hm.eventually (hb.isOpen.mem_nhds he))).exists
  exact Or.inr ⟨n,index n (τ B z),le_of_lt hn,hw⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem adapted (hb : IsClopen B) : AtTime (filtration E) (τ B) (occurs B) := by
  intro t ht
  have hm {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ t) :
      MeasurableSet[filtration E t] {z | X z u ∈ B} :=
    (filtration E).mono hu' _ (Sample.adapted u hu hb.isOpen.measurableSet)
  have he : byTime B t = {z | X z t ∈ B} ∪
      ⋃ n, ⋃ k, {z | atGrid n k ≤ t ∧ X z (atGrid n k) ∈ B} := by
    ext z
    simp only [mem_union,mem_setOf_eq,mem_iUnion]
    refine ⟨witness B hb,?_⟩
    rintro (h|⟨n,k,h,h'⟩)
    · exact known B ht le_rfl h
    exact known B (by unfold atGrid;positivity) h h'
  change MeasurableSet[filtration E t] (byTime B t)
  rw [he]
  refine (hm ht le_rfl).union (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => ?_)
  by_cases h : atGrid n k ≤ t
  · simpa only [h,true_and] using hm (by unfold atGrid;positivity) h
  simp [h]

theorem finite_meas (hb : IsClopen B) : MeasurableSet (occurs B) := by
  have he : occurs B = ⋃ n : ℕ, byTime B (n:ℝ) := by
    ext z
    simp only [mem_iUnion]
    exact ⟨fun hz => ⟨⌈τ B z⌉₊,hz,Nat.le_ceil (τ B z)⟩,fun ⟨_,hz⟩ => hz.1⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (filtration E).le _ _ (adapted B hb _ (Nat.cast_nonneg n))

theorem measurable (hb : IsClopen B) : Measurable (τ B) := by
  refine measurable_of_Iic fun t => ?_
  rcases lt_or_ge t 0 with ht|ht
  · have he : τ B ⁻¹' Iic t = ∅ := eq_empty_iff_forall_notMem.mpr fun z h =>
      (not_le.mpr ht) ((nonneg B z).trans h)
    rw [he]
    exact MeasurableSet.empty
  have he : τ B ⁻¹' Iic t = byTime B t ∪ (occurs B)ᶜ := by
    ext z
    by_cases hz : (times B z).Nonempty
    · simp [byTime,occurs,hz]
    simp [byTime,occurs,τ,not_nonempty_iff_eq_empty.mp hz,ht]
  rw [he]
  exact ((filtration E).le _ _ (adapted B hb _ ht)).union (finite_meas B hb).compl

end Hit

end RenewableSelfRevision.HistoricalFieldPaths
