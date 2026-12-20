import RenewableSelfRevision.Boundary.Envelope

noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory
open scoped Classical

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E J R : Set Ω} {u v : Ω → ℝ} {a b : Ω → Option A} {δ β : ℝ}

theorem first_error (μ : Measure Ω) [IsProbabilityMeasure μ] (errors : ℕ → Set Ω)
    (d : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, μ.real {ω | ω ∈ errors i ∧ ∀ j < i, ω ∉ errors j} ≤
      d i * μ.real {ω | ∀ j < i, ω ∉ errors j}) (hn : ∀ i < n, 0 ≤ d i) :
    μ.real {ω | ∃ i < n, ω ∈ errors i} ≤ ∑ i ∈ Finset.range n, d i := by
  let F (i : ℕ) := {ω | ω ∈ errors i ∧ ∀ j < i, ω ∉ errors j}
  have hu : {ω | ∃ i < n, ω ∈ errors i} ⊆ ⋃ i ∈ Finset.range n, F i := by
    rintro ω ⟨i,hi,hω⟩
    have hh : ∃ j, ω ∈ errors j := ⟨i,hω⟩
    exact Set.mem_iUnion₂.mpr ⟨Nat.find hh,Finset.mem_range.mpr
      (lt_of_le_of_lt (Nat.find_min' hh hω) hi),Nat.find_spec hh,fun _ hj => Nat.find_min hh hj⟩
  refine ((measureReal_mono hu).trans (measureReal_biUnion_finset_le _ _)).trans ?_
  refine Finset.sum_le_sum fun i hi => (h i (Finset.mem_range.mp hi)).trans ?_
  exact mul_le_of_le_one_right (hn i (Finset.mem_range.mp hi))
    ((measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one)

namespace Ceiling
variable [Fintype A] [Nonempty A] (C : Ceiling A)

theorem bound [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]
    (ha : Measurable a) (hb : Measurable b)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hu' : ∀ᵐ w ∂μ, u w ≤ 1) (hv' : ∀ᵐ w ∂μ, v w ≤ 1)
    (he : MeasurableSet E) (hd : μ.real E ≤ δ)
    (hp : ∀ᵐ w ∂μ, w ∉ E → u w ≤ read C.plus (a w) ∧ v w ≤ read C.minus (b w)) :
    service μ u v ≤ δ + ∫ w, C.regular E a b w ∂μ ∧
    δ + (∫ w, C.regular E a b w ∂μ) ≤ δ + C.U + (C.V-C.U)*μ.real (splitEvent a b) := by
  have hm : MeasurableSet (splitEvent a b) :=
    (ha.prodMk hb) (Set.to_countable {p : Option A × Option A | disagree p.1 p.2}).measurableSet
  have hc : Measurable (fun w => C.charge (a w) (b w)) :=
    (measurable_of_countable (fun p : Option A × Option A => C.charge p.1 p.2)).comp
      (ha.prodMk hb)
  have hi : Integrable (C.regular E a b) μ := by
    refine Integrable.indicator (Integrable.of_bound hc.aestronglyMeasurable C.V ?_) he.compl
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (C.charge_nn _ _)]
      exact C.any _ _
  exact ⟨C.live hu hv hu' hv' he hd hi hp,by linarith [C.response hi hm]⟩

omit [IsProbabilityMeasure μ] in
theorem needed {s : ℝ} {D : Set Ω} (hv : C.U < C.V)
    (hh : s ≤ δ + C.U + (C.V-C.U)*μ.real D) :
    (s-C.U-δ)/(C.V-C.U) ≤ μ.real D := (div_le_iff₀ (sub_pos.mpr hv)).mpr (by linarith)

theorem without {s : ℝ} {D : Set Ω} (hh : s ≤ δ + C.U + (C.V-C.U)*μ.real D)
    (hD : D ⊆ R) (hR : μ.real R ≤ β) :
    s ≤ C.U + (C.V-C.U)*β + δ := by
  have hu := mul_le_mul_of_nonneg_left ((measureReal_mono hD).trans hR)
    (sub_nonneg.mpr C.ordered)
  linarith

theorem through {s : ℝ} {D : Set Ω} (hv : C.U < C.V)
    (hh : s ≤ δ + C.U + (C.V-C.U)*μ.real D)
    (hD : D ⊆ R ∪ J) (hR : μ.real R ≤ β) :
    max 0 ((s-C.U-δ)/(C.V-C.U) - β) ≤ μ.real J := by
  have hu := ((C.needed hv hh).trans (measureReal_mono hD)).trans (measureReal_union_le R J)
  exact max_le measureReal_nonneg (by linarith)

end Ceiling
end RenewableSelfRevision.Boundary
