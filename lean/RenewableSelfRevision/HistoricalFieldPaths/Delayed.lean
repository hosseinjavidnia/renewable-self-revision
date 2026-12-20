import RenewableSelfRevision.HistoricalFieldPaths.Success

/-! Any finite set of observations made after the successful stop
is known by the correspondingly delayed time. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Future
open Sample HistoricalFieldClosure.Stopping
open scoped NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
abbrev Ω (E : Type*) [TopologicalSpace E] := ℕ → Memory E
variable {τ : Ω E → ℝ} {A : Set (Ω E)}

omit [MeasurableSpace E] in
def path (τ : Ω E → ℝ) (z : Ω E) (u : ℝ≥0) := Sample.X z (τ z+u)

omit [MeasurableSpace E] in
def tests (τ : Ω E → ℝ) (A : Set (Ω E)) (s : Finset ℝ≥0) (B : ℝ≥0 → Set E) :=
  A ∩ (path τ ⁻¹' (s : Set ℝ≥0).pi B)

theorem delay (hp : ∀ z, 0 ≤ τ z) (ha : AtTime (filtration E) τ A) (s : ℝ≥0) :
    AtTime (filtration E) (fun z => τ z+s) A := by
  intro t ht
  simp only [← le_sub_iff_add_le]
  by_cases h : s ≤ t
  · exact (filtration E).mono (sub_le_self t s.coe_nonneg) _ (ha _ (sub_nonneg.mpr h))
  have he : {z | τ z ≤ t-s} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
    h (sub_nonneg.mp ((hp z).trans hz))
  rw [he,inter_empty]
  exact @MeasurableSet.empty _ (filtration E t)

theorem cap (hp : ∀ z, 0 ≤ τ z) (ha : AtTime (filtration E) τ A) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[filtration E t] ((A ∩ {z | τ z ≤ t}).indicator τ) := by
  let B := A ∩ {z | τ z ≤ t}
  have hm := ha t ht
  refine measurable_of_Iic fun u => ?_
  rcases lt_or_ge u 0 with hu|hu
  · have he : B.indicator τ ⁻¹' Iic u = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (not_le.mpr hu) ((indicator_nonneg (fun z _ => hp z) z).trans hz)
    rw [he]
    exact @MeasurableSet.empty _ (filtration E t)
  have he : B.indicator τ ⁻¹' Iic u = (A ∩ {z | τ z ≤ min t u}) ∪ Bᶜ := by
    ext z
    by_cases hz : z ∈ B
    · simp [hz,hz.1,show τ z ≤ t from hz.2]
    simp [hz,hu]
  rw [he]
  exact ((filtration E).mono (min_le_left _ _) _ (ha _ (le_min ht hu))).union hm.compl

variable [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]

theorem past_sample {t : ℝ} (ht : 0 ≤ t)
    {u : Ω E → ℝ} (hu : Measurable[filtration E t] u)
    (hb : ∀ z, u z ∈ Icc 0 t) : Measurable[filtration E t] (fun z => Sample.X z (u z)) := by
  letI : MeasurableSpace (Ω E) := filtration E t
  let F (n : ℕ) (z : Ω E) := Sample.X z (min t (upper n (u z)))
  have hm (n) : Measurable[filtration E t] (F n) := by
    have hh : Measurable (index n) :=
      (show Monotone (index n) from fun _ _ h =>
        Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity))).measurable
    exact Sample.counted (f:=fun z i => X z (min t (atGrid n i)))
      (fun i => (Measurable.mono (Sample.adapted _ (le_min ht (show 0 ≤ atGrid n i
        from by unfold atGrid; positivity))) ((filtration E).mono (min_le_left _ _)) le_rfl))
      (@measurable_id _ (filtration E t)) (hh.comp hu)
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun z => ?_)
  have he : Tendsto (fun n => upper n (u z)) atTop (𝓝[≥] (u z)) := by
    simpa using upper_right (hb z).1 0
  obtain ⟨hl,hh⟩ := tendsto_nhdsWithin_iff.mp he
  have h : Tendsto (fun n => min t (upper n (u z))) atTop (𝓝[≥] (u z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hh.mono fun n hn => le_min (hb z).2 hn⟩
    simpa [min_eq_right (hb z).2] using (tendsto_const_nhds (x:=t)).min hl
  exact (Sample.right z _ (hb z).1).tendsto.comp h

end Future

end RenewableSelfRevision.HistoricalFieldPaths
