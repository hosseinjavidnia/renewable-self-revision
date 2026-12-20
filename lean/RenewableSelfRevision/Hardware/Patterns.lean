import RenewableSelfRevision.Hardware.Hits
import RenewableSelfRevision.Hardware.Grain

open Set Real MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware.Marks

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Marks I μ)

def pattern (T s : Finset I) := (⋂ i ∈ s, M.hit i) ∩ (⋃ i ∈ T \ s, M.hit i)ᶜ

theorem exact_pattern (T s : Finset I) :
    μ.real (M.pattern T s) = (∏ i ∈ s, μ.real (M.hit i)) *
      ∏ i ∈ T \ s, (1-μ.real (M.hit i)) := by
  let V := T \ s
  have he : M.uses (s:Set I) (⋂ i ∈ s, M.hit i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi => M.basic hi
  have hf : M.uses (V:Set I) (⋃ i ∈ V, M.hit i) :=
    MeasurableSet.biUnion V.countable_toSet fun i hi => M.basic hi
  have hd : Disjoint (s:Set I) (V:Set I) :=
    Set.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hv : (V:Set I).PairwiseDisjoint (fun i => ({i} : Set I)) :=
    fun _ _ _ _ h => by simp [h]
  rw [pattern,M.pair he (MeasurableSet.compl hf) hd, M.all,
    measureReal_compl (M.measurable hf),measureReal_univ_eq_one,
    M.any V _ M.hit (fun i => M.basic (mem_singleton i)) hv,sub_sub_cancel]

theorem lower_pattern {T s : Finset I} {m i : ℕ} {a z x : ℝ} (ha : 0 ≤ a)
    (hz : z ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hm : T.card ≤ m) (hs : s ⊆ T)
    (hi : s.card = i) (hp : ∀ j ∈ T, a*x ≤ μ.real (M.hit j) ∧ z ≤ 1 - μ.real (M.hit j)) :
    a^i*z^m*x^i ≤ μ.real (M.pattern T s) := by
  rw [M.exact_pattern,mul_right_comm,←mul_pow,←hi,← Finset.prod_const]
  refine mul_le_mul (Finset.prod_le_prod (fun j _ => by positivity)
    (fun j hj => (hp j (hs hj)).1)) ?_ (pow_nonneg hz.1 _) (by positivity)
  have he := pow_le_pow_of_le_one hz.1 hz.2 ((Finset.card_le_card
    (Finset.sdiff_subset (s:=T) (t:=s))).trans hm)
  rw [← Finset.prod_const] at he
  exact he.trans (Finset.prod_le_prod (fun _ _ => hz.1) fun j hj => (hp j (mem_sdiff.mp hj).1).2)

def needed (T : Finset I) (i : ℕ) := ⋃ s ∈ T.powersetCard i, ⋂ j ∈ s, M.hit j

omit [IsProbabilityMeasure μ] in
theorem supported (T : Finset I) (i : ℕ) : M.uses (T:Set I) (M.needed T i) :=
  MeasurableSet.biUnion (T.powersetCard i).countable_toSet fun s hs =>
    MeasurableSet.biInter s.countable_toSet fun _j hj => M.basic ((mem_powersetCard.mp hs).1 hj)

omit [IsProbabilityMeasure μ] in
theorem upper_cells {T : Finset I} {m : ℕ} (hm : T.card ≤ m) (i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : ∀ j ∈ T, μ.real (M.hit j) ≤ x) :
    μ.real (M.needed T i) ≤ (m.choose i:ℝ)*x^i := by
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _s ∈ T.powersetCard i, x^i := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hl,hi⟩ := mem_powersetCard.mp hs
      rw [M.all,←hi,←prod_const]
      exact prod_le_prod (fun _ _ => measureReal_nonneg) fun j hj => hp _ (hl hj)
    _ ≤ _ := by
      rw [sum_const,card_powersetCard,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose i hm) (by positivity)

theorem two_regions {T V : Finset I} {m i : ℕ} (hm : T.card ≤ m) (hv : V.card ≤ m)
    (hd : Disjoint T V) {x : ℝ} (hx : 0 ≤ x)
    (hp : ∀ j ∈ T ∪ V, μ.real (M.hit j) ≤ x)
    {A B : Set Ω} (ha : A ⊆ M.needed T i) (hb : B ⊆ M.needed V i) :
    μ.real (A ∩ B) ≤ ((m.choose i:ℝ)*x^i)^2 := by
  apply (measureReal_mono (Set.inter_subset_inter ha hb)).trans
  rw [M.pair (M.supported _ _) (M.supported _ _) (by simpa using hd),sq]
  exact mul_le_mul (M.upper_cells hm i hx fun j h => hp _ (mem_union_left _ h))
    (M.upper_cells hv i hx fun j h => hp _ (mem_union_right _ h)) measureReal_nonneg
      (by positivity)

end RenewableSelfRevision.Hardware.Marks
