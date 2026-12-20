import RenewableSelfRevision.HistoricalSignalAudit.Success

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit
open MeasureTheory Set Relation Filter Topology
open scoped ENNReal Classical

variable {S W : Type*}

theorem excludes {R : S → S → Prop} {F K : Set S} {x : S}
    (hx : x ∈ F) (hr : ∀ i j,i ∈ F → R i j → j ∈ F) (hd : Disjoint F K)
    {y : S} (hy : ReflTransGen R x y) : y ∉ K := by
  have he : y ∈ F := by
    induction hy with
    | refl => exact hx
    | tail _ h ih => exact hr _ _ ih h
  exact disjoint_left.mp hd he

theorem absent [MeasurableSpace W] (μ : Measure W) (X : W → ℝ → S)
    {R : S → S → Prop} {F K : Set S} {x : S}
    (hx : x ∈ F) (hr : ∀ i j,i ∈ F → R i j → j ∈ F) (hd : Disjoint F K)
    (h : ∀ n : ℕ, ∀ᵐ w ∂μ,∀ t ∈ Icc (0:ℝ) n,ReflTransGen R x (X w t)) :
    μ {w | ∃ t ≥ (0:ℝ), X w t ∈ K} = 0 := by
  have he : ∀ᵐ w ∂μ,¬∃ t ≥ (0:ℝ), X w t ∈ K := by
    filter_upwards [ae_all_iff.mpr h] with w hw
    rintro ⟨t,ht,hu⟩
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact excludes hx hr hd (hw n t ⟨ht,hn.le⟩) hu
  simpa only [ae_iff,not_not] using he

variable [MeasurableSpace S]
theorem escape (ν : Measure S) [IsProbabilityMeasure ν] (P : S → Measure S)
    (L : S → ℕ) (hl : Measurable L) (hu : ∀ n, ∃ x,n < L x)
    (hm : ∀ x,∀ᵐ y ∂P x,L x ≤ L y) {c : ℝ≥0∞}
    (hc : ∀ x,∀ A : Set S,MeasurableSet A → c*ν A ≤ P x A) : c=0 := by
  by_contra hn
  have hz (n : ℕ) : ν {y | L y ≤ n} = 0 := by
    obtain ⟨x,hx⟩ := hu n
    have he : P x {y | L y ≤ n} = 0 := by
      exact measure_mono_null (fun y hy => not_le.mpr
        (lt_of_le_of_lt (show L y ≤ n from hy) hx)) (ae_iff.mp (hm x))
    have hi := hc x {y | L y ≤ n} (hl measurableSet_Iic)
    rw [he,nonpos_iff_eq_zero,mul_eq_zero] at hi
    exact hi.resolve_left hn
  have h : (⋃ n : ℕ,{y | L y ≤ n}) = univ := by ext y;simp;exact ⟨_,le_rfl⟩
  have hh := measure_iUnion_null hz
  rw [h,measure_univ] at hh
  exact one_ne_zero hh

theorem transfers {T : Type*} [MeasurableSpace T]
    (P : S → Measure S) (L : S → T) (hl : Measurable L)
    {ν : Measure T} {c : ℝ≥0∞}
    (h : ∀ x,∀ A : Set T,MeasurableSet A → c*ν A ≤ P x (L ⁻¹' A))
    (x : S) (A : Set T) (ha : MeasurableSet A) : c*ν A ≤ (P x).map L A := by
  rw [Measure.map_apply hl ha]
  exact h x A ha

end RenewableSelfRevision.HistoricalSignalAudit
