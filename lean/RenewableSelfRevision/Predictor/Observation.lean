import RenewableSelfRevision.Predictor.Detector

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

variable {Ω' H : Type*} [MeasurableSpace Ω'] [MeasurableSpace H] {ν : Measure Ω'}
    {x : Ω → H} {y : Ω' → H}

theorem indistinguishable (hx : Measurable x) (hy : Measurable y) (h : μ.map x = ν.map y)
    {A : Set H} (ha : MeasurableSet A) : μ.real (x ⁻¹' A) = ν.real (y ⁻¹' A) := by
  rw [measureReal_def,measureReal_def,←Measure.map_apply hx ha,←Measure.map_apply hy ha,h]

theorem observation_limit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : Measurable x) (hy : Measurable y) (h : μ.map x = ν.map y)
    (live : Set H) (pick : H → Bool) (hl : MeasurableSet live) (hp : Measurable pick)
    {A : Set Ω} {B : Set Ω'}
    (ha : A ⊆ x ⁻¹' (live ∩ pick ⁻¹' {true}))
    (hb : B ⊆ y ⁻¹' (live ∩ pick ⁻¹' {false})) :
    (μ.real A + ν.real B)/2 ≤ μ.real (x ⁻¹' live)/2 := by
  have ht := hl.inter (hp (measurableSet_singleton false))
  refine div_le_div_of_nonneg_right
    ((add_le_add (measureReal_mono ha) (measureReal_mono hb)).trans ?_) (by norm_num)
  rw [←indistinguishable hx hy h ht,←measureReal_union _ (hx ht)]
  · exact measureReal_mono (union_subset (preimage_mono inter_subset_left)
      (preimage_mono inter_subset_left))
  exact disjoint_left.mpr fun _ h h' => (show true ≠ false by decide)
    ((show pick _ = true from h.2).symm.trans h'.2)

variable {I : Type*}

theorem regret {V P : I → ℝ} {a : I} {ε : ℝ} (h : ∀ i, |P i - V i| ≤ ε)
    (ha : ∀ i, P i ≤ P a) (i : I) : V i - 2*ε ≤ V a := by
  linarith [(abs_le.mp (h a)).2,(abs_le.mp (h i)).1,ha i]

theorem virtual_trial [Fintype I] {V P : I → ℝ} {a : I} {ε s : ℝ}
    (h : ∀ i, |P i - V i| ≤ ε) (ha : ∀ i, P i ≤ P a) (hs : 0 ≤ s) :
    s*(Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨a⟩) V - 2*ε) ≤ s*V a := by
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) hs
  exact Finset.sup'_le _ _ (fun i _ => sub_le_iff_le_add.mp (regret h ha i))

theorem sharp_regret {ε : ℝ} (h : 0 ≤ ε) (he : ε ≤ 1/2) :
    ∃ V P : Bool → ℝ, (∀ i, V i ∈ Icc (0:ℝ) 1 ∧ |P i - V i| ≤ ε ∧ P i ≤ P false) ∧
      V true - V false = 2*ε := by
  refine ⟨fun i => if i then 2*ε else 0,fun _ => ε,?_,by simp⟩
  intro i
  cases i <;> simp only [mem_Icc,abs_le,Bool.false_eq_true,if_false,if_true] <;>
    (repeat' constructor) <;> linarith

end RenewableSelfRevision.Predictor

