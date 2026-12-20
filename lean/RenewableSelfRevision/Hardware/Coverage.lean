import RenewableSelfRevision.Hardware.Threshold

open Set Real Filter MeasureTheory Topology
noncomputable section
namespace RenewableSelfRevision.Hardware

/- History-conditional probability of a hit in the next region given all
previous misses. Its arbitrary value after a certain hit has no effect. -/
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Set Ω)

def missAt (n : ℕ) := (⋃ i ∈ Finset.range n, A i)ᶜ
def remain (n : ℕ) := μ.real (missAt A n)
def hazard (n : ℕ) := 1 - remain μ A (n+1) / remain μ A n

variable [IsProbabilityMeasure μ]

theorem step (h : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    hazard μ A n ∈ Icc (0:ℝ) 1 ∧
    remain μ A n * hazard μ A n = μ.real (missAt A n ∩ A n) ∧
    remain μ A (n+1) = remain μ A n*(1-hazard μ A n) := by
  let D := missAt A n
  let E := missAt A (n+1)
  have he : E = D \ A n := by simp [E,D,missAt,Finset.range_add_one,Set.diff_eq,inter_comm]
  have hs : E ⊆ D := he ▸ Set.diff_subset
  have hh := measureReal_mono (μ := μ) hs
  have hx : μ.real D = μ.real E + μ.real (D ∩ A n) := by
    have hm : MeasurableSet D := (MeasurableSet.biUnion (Finset.range n).countable_toSet
      (fun i _ => h i)).compl
    rw [he,← measureReal_union (by exact disjoint_sdiff_left.mono_right inter_subset_right)
      (hm.inter (h n)),Set.diff_union_inter]
  have hd : 0 ≤ μ.real D := measureReal_nonneg
  have hn : 0 ≤ μ.real E := measureReal_nonneg
  change 1-μ.real E/μ.real D ∈ _ ∧ μ.real D*(1-μ.real E/μ.real D) = _ ∧
    μ.real E = μ.real D*(1-(1-μ.real E/μ.real D))
  by_cases hp : μ.real D = 0
  · have he' : μ.real E = 0 := by linarith
    have hu : μ.real (D ∩ A n) = 0 := by linarith
    rw [hp,he']
    change _ ∧ _ = μ.real (D ∩ A n) ∧ _
    simp [hu]
  have hu : μ.real E/μ.real D ≤ 1 := (div_le_one (lt_of_le_of_ne hd (Ne.symm hp))).mpr hh
  refine ⟨⟨sub_nonneg.mpr hu,sub_le_self _ (div_nonneg hn hd)⟩,?_,?_⟩
  · rw [mul_sub,mul_one,mul_div_cancel₀ _ hp]
    exact sub_eq_of_eq_add' hx
  rw [sub_sub_cancel,mul_div_cancel₀ _ hp]

theorem chain (h : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    remain μ A n = ∏ i ∈ Finset.range n, (1-hazard μ A i) := by
  induction n with
  | zero => simp [remain,missAt]
  | succ n ih => rw [(step μ A h n).2.2,Finset.prod_range_succ,ih]

theorem chance_eq (h : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ.real (⋃ i ∈ Finset.range n, A i) = 1 - ∏ i ∈ Finset.range n, (1-hazard μ A i) := by
  have hm : MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
    MeasurableSet.biUnion (Finset.range n).countable_toSet fun i _ => h i
  rw [←chain μ A h,remain,missAt,measureReal_compl hm,measureReal_univ_eq_one]
  ring

def level (u : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (∃ i < n, u i = 1) ∨ x ≤ -∑ i ∈ Finset.range n, log (1-u i)

theorem exact_threshold (h : ∀ i, MeasurableSet (A i)) (n : ℕ) (x : ℝ) :
    1-exp (-x) ≤ μ.real (⋃ i ∈ Finset.range n, A i) ↔ level (hazard μ A) n x := by
  rw [chance_eq μ A h, sub_le_sub_iff_left, level]
  by_cases hp : ∃ i < n, hazard μ A i = 1
  · obtain ⟨i,hi,hh⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by rw [hh,sub_self])]
    exact iff_of_true (exp_pos _).le (Or.inl ⟨i,hi,hh⟩)
  have hd (i : ℕ) (hi : i ∈ Finset.range n) : 0 < 1-hazard μ A i :=
    sub_pos.mpr (lt_of_le_of_ne (step μ A h i).1.2 fun he => hp ⟨i,Finset.mem_range.mp hi,he⟩)
  rw [or_iff_right hp, ←log_le_iff_le_exp (Finset.prod_pos hd), Real.log_prod _ _
    (fun i hi => (hd i hi).ne')]
  constructor <;> intro he <;> linarith

theorem sufficient (h : ∀ i, MeasurableSet (A i)) (n : ℕ) {b : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) (hh : ∀ i < n, 0 < remain μ A i → b ≤ hazard μ A i) :
    1-(1-b)^n ≤ μ.real (⋃ i ∈ Finset.range n, A i) := by
  rw [chance_eq μ A h]
  apply sub_le_sub_left
  rw [←Finset.card_range n,←Finset.prod_const, Finset.card_range]
  apply Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (step μ A h i).1.2)
  intro i hi
  by_cases hp : 0 < remain μ A i
  · exact sub_le_sub_left (hh i (Finset.mem_range.mp hi) hp) 1
  have he : remain μ A i = 0 := le_antisymm (le_of_not_gt hp) measureReal_nonneg
  simpa [hazard,he] using hb.2

theorem divergent {P : ℕ → ℝ} (h : ∀ n, P n ≤ 1) (u : ℕ → ℕ → ℝ)
    (test : ∀ n x, 1-exp (-x) ≤ P n ↔ level (u n) n x) :
    Tendsto P atTop (𝓝 1) ↔ ∀ x, ∀ᶠ n in atTop, level (u n) n x := by
  constructor
  · intro hm x
    filter_upwards [hm.eventually (lt_mem_nhds (sub_lt_self 1 (exp_pos (-x))))] with n hn
    exact (test n x).mp hn.le
  intro hh
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨x,hx⟩ := (Real.tendsto_exp_atBot.eventually
      (gt_mem_nhds (sub_pos.mpr hb))).exists
    filter_upwards [hh (-x)] with n hn
    have he := (test n (-x)).mpr hn
    rw [neg_neg] at he
    linarith
  intro b hb
  exact Eventually.of_forall fun n => (h n).trans_lt hb

end RenewableSelfRevision.Hardware
