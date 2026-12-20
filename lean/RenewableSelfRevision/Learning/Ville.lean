import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace RenewableSelfRevision.Learning

variable {Ω ι : Type*} {m : MeasurableSpace Ω}
  [LinearOrder ι] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ι m}
  {X : ι → Ω → ℝ} {a : ℝ}

/-- The event of reaching a level at a finite list of observation times. -/
def hit (X : ι → Ω → ℝ) (a : ℝ) (T : Finset ι) : Set Ω := {ω | ∃ i ∈ T, a ≤ X i ω}

omit [IsFiniteMeasure μ] in
theorem hit_measurable (hX : Supermartingale X F μ) (a : ℝ) (T : Finset ι)
    {t : ι} (ht : ∀ i ∈ T, i ≤ t) : MeasurableSet[F t] (hit X a T) := by
  have he : hit X a T = ⋃ i ∈ (T : Set ι), {ω | a ≤ X i ω} := by ext ω; simp [hit]
  rw [he]
  refine MeasurableSet.biUnion T.countable_toSet fun i hi => ?_
  exact F.mono (ht i hi) _ (measurableSet_le measurable_const (hX.stronglyMeasurable i).measurable)

/-- At the last observation either a previous level crossing has paid a, or
the nonnegative capital is carried forward. The same induction works on all grids. -/
theorem ville_finset_balance [OrderBot ι] (hX : Supermartingale X F μ) (ha : 0 ≤ a)
    (T : Finset ι) (u : ι) (hu : ∀ i ∈ T, i ≤ u) :
    a * μ.real (hit X a T) + ∫ ω in (hit X a T)ᶜ, X u ω ∂μ ≤ ∫ ω, X ⊥ ω ∂μ := by
  induction T using Finset.induction_on_max generalizing u with
  | h0 =>
    simpa [hit] using hX.setIntegral_le (bot_le : (⊥ : ι) ≤ u) MeasurableSet.univ
  | step t T ht ih =>
    have htu := hu t (Finset.mem_insert_self _ _)
    have hT : ∀ i ∈ T, i ≤ t := fun i hi => (ht i hi).le
    specialize ih t hT
    let A := hit X a T
    let B := Aᶜ ∩ {ω | a ≤ X t ω}
    let C := hit X a (insert t T)
    have hmC : MeasurableSet[F t] C := by
      apply hit_measurable hX
      simp only [Finset.mem_insert]
      rintro i (rfl | hi)
      · exact le_rfl
      · exact hT i hi
    have hmB : MeasurableSet B :=
      F.le t _ ((hit_measurable hX a T hT).compl.inter
        (measurableSet_le measurable_const (hX.stronglyMeasurable t).measurable))
    have hC : C = A ∪ B := by
      have hh : C = {ω | a ≤ X t ω} ∪ A := by ext ω; simp [C, A, hit]
      rw [hh]
      ext ω
      simp only [B, mem_compl_iff, mem_union, mem_inter_iff]
      tauto
    have hd : Disjoint B Cᶜ := by
      rw [hC, Set.disjoint_left]
      exact fun _ hb hc => hc (Or.inr hb)
    have hU : B ∪ Cᶜ = Aᶜ := by rw [hC]; ext ω; simp only [B, mem_compl_iff, mem_union, mem_inter_iff]; tauto
    have hs := setIntegral_union (μ := μ) hd (F.le t _ hmC.compl)
      (hX.integrable t).integrableOn (hX.integrable t).integrableOn
    rw [hU] at hs
    have hb := setIntegral_ge_of_const_le hmB (measure_ne_top μ _)
      (show ∀ ω ∈ B, a ≤ X t ω from fun _ h => h.2) (hX.integrable t).integrableOn
    have hm := mul_le_mul_of_nonneg_left (measureReal_union_le (μ := μ) A B) ha
    rw [← hC, mul_add] at hm
    have hstep := hX.setIntegral_le htu hmC.compl
    change a * μ.real C + ∫ ω in Cᶜ, X u ω ∂μ ≤ _
    change a * μ.real A + ∫ ω in Aᶜ, X t ω ∂μ ≤ _ at ih
    linarith



variable [OrderBot ι]

theorem ville_finset (hX : Supermartingale X F μ) (ha : 0 < a) (hn : 0 ≤ X)
    (h0 : ∫ ω, X ⊥ ω ∂μ ≤ 1) (T : Finset ι) :
    μ.real (hit X a T) ≤ 1 / a := by
  let t := T.sup id
  have ht : ∀ i ∈ T, i ≤ t := fun _ hi => Finset.le_sup (f := id) hi
  rw [le_div_iff₀ ha, mul_comm]
  exact (le_add_of_nonneg_right (integral_nonneg (μ := μ.restrict (hit X a T)ᶜ) (hn t))).trans
    ((ville_finset_balance hX ha.le T t ht).trans h0)

theorem ville_countable {J : Type*} [Countable J] (grid : J → ι)
    (hX : Supermartingale X F μ) (ha : 0 < a) (hn : 0 ≤ X)
    (h0 : ∫ ω, X ⊥ ω ∂μ ≤ 1) :
    μ.real {ω | ∃ j, a ≤ X (grid j) ω} ≤ 1 / a := by
  classical
  let U := fun s : Finset J => hit X a (s.image grid)
  have he : {ω | ∃ j, a ≤ X (grid j) ω} = ⋃ s, U s := by
    ext ω
    constructor
    · rintro ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨{j}, grid j, Finset.mem_image_of_mem _ (by simp), hj⟩
    · intro h
      obtain ⟨s, i, hi, hω⟩ := mem_iUnion.mp h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j, hω⟩
  have hm : Monotone U := by
    rintro s t h ω ⟨i, hi, hω⟩
    exact ⟨i, (Finset.image_mono grid h : s.image grid ⊆ t.image grid) hi, hω⟩
  have hn' := (one_div_pos.mpr ha).le
  rw [he, measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal hn'
  rw [hm.measure_iUnion]
  exact iSup_le fun s => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hn').mpr
    (ville_finset hX ha hn h0 (s.image grid))

theorem ville_nat {G : Filtration ℕ m} {M : ℕ → Ω → ℝ} (hM : Supermartingale M G μ)
    (ha : 0 < a) (hn : 0 ≤ M) (h0 : ∫ ω, M 0 ω ∂μ ≤ 1) :
    μ.real {ω | ∃ n, a ≤ M n ω} ≤ 1 / a := ville_countable id hM ha hn h0

end RenewableSelfRevision.Learning

