import RenewableSelfRevision.Learning.Trials

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}

variable [IsProbabilityMeasure μ]

/-- Every inspection at the specified retained count is covered simultaneously.
A run that never gets there contributes no error. -/
theorem attained_bound (T : Trials μ F) (n r : ℝ) (hr : 0 ≤ r) :
    μ.real {ω | ∃ k, retained T k ω = n ∧ n*r ≤ |centeredScore T k ω|} ≤
      2 / exp (n*r^2/2) := by
  let a := exp (n*r^2/2)
  have he : {ω | ∃ k, retained T k ω = n ∧ n*r ≤ |centeredScore T k ω|} ⊆
      {ω | ∃ k, a ≤ capital T r k ω} ∪ {ω | ∃ k, a ≤ capital T (-r) k ω} := by
    rintro ω ⟨k, hk, hv⟩
    rcases le_abs.mp hv with h | h
    · left
      refine ⟨k, ?_⟩
      rw [capital, hk]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left h hr]
    · right
      refine ⟨k, ?_⟩
      rw [capital, hk]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left h hr]
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  apply (add_le_add (trial_crossing T r (exp_pos _)) (trial_crossing T (-r) (exp_pos _))).trans
  exact le_of_eq (by ring)

/-- Countable budgets stated as uniform bounds on partial sums. -/
theorem spending (A : ℕ → Set Ω) (b : ℕ → ℝ) {α : ℝ} (hb : ∀ i, μ.real (A i) ≤ b i)
    (hs : ∀ n, ∑ i ∈ Finset.range n, b i ≤ α) : μ.real (⋃ i, A i) ≤ α := by
  let U := fun n => ⋃ i ∈ Finset.range n, A i
  have he : (⋃ i, A i) = ⋃ n, U n := by
    ext ω
    simp only [U, mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨i+1, i, Finset.mem_range.mpr (Nat.lt_succ_self _), hi⟩,
      fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩⟩
  have hm : Monotone U := by
    intro i j hij
    exact iUnion₂_mono' fun k hk => ⟨k, Finset.range_mono hij hk, Subset.rfl⟩
  have ha : 0 ≤ α := by simpa using hs 0
  rw [he, measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal ha
  rw [hm.measure_iUnion]
  refine iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) ha).mpr ?_
  exact (measureReal_biUnion_finset_le (Finset.range n) A).trans
    ((Finset.sum_le_sum (fun i _ => hb i)).trans (hs n))

def radius (δ n : ℝ) : ℝ := sqrt (2 * log (2*n*(n+1)/δ) / n)

def missed (T : Trials μ F) (δ : ℝ) (i : ℕ) :=
  {ω | ∃ k, retained T k ω = (i:ℝ)+1 ∧
    ((i:ℝ)+1)*radius δ ((i:ℝ)+1) ≤ |centeredScore T k ω|}

theorem coverage_prefix (T : Trials μ F) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (i : ℕ) :
    μ.real (missed T δ i) ≤ δ / ((i:ℝ)+1) - δ / ((i:ℝ)+1+1) := by
  let n := (i:ℝ)+1
  have hn : 1 ≤ n := by unfold n; simp
  have hp : 0 < n := by linarith
  have hL : 0 ≤ log (2*n*(n+1)/δ) := by
    apply log_nonneg
    rw [le_div_iff₀ hδ]
    nlinarith
  refine (attained_bound T n (radius δ n) (sqrt_nonneg _)).trans ?_
  have hsq : n * (radius δ n)^2 / 2 = log (2*n*(n+1)/δ) := by
    rw [radius, sq_sqrt (by positivity)]
    field_simp
  rw [hsq, exp_log (by positivity)]
  change 2 / (2*n*(n+1)/δ) ≤ δ/n - δ/(n+1)
  exact le_of_eq (by field_simp; ring)

theorem coverage (T : Trials μ F) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) :
    μ.real (⋃ i, missed T δ i) ≤ δ := by
  refine spending _ _ (coverage_prefix T hδ hd) ?_
  intro n
  let b := fun i : ℕ => δ / ((i:ℝ)+1)
  have he := Finset.sum_range_sub' b n
  simp only [b, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one] at he
  rw [he]
  exact sub_le_self _ (by positivity)


def rawScore (T : Trials μ F) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, T.keep i ω * T.mark i ω

def meanScore (T : Trials μ F) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, T.keep i ω * T.mean i ω

omit [IsProbabilityMeasure μ] in
theorem score_eq (T : Trials μ F) (n : ℕ) (ω : Ω) :
    centeredScore T n ω = rawScore T n ω - meanScore T n ω := by
  simp only [centeredScore, increment, mul_sub, Finset.sum_sub_distrib, rawScore, meanScore]

omit [IsProbabilityMeasure μ] in
theorem natural_count (T : Trials μ F) (n : ℕ) (ω : Ω) :
    ∃ k : ℕ, retained T n ω = k := by
  induction n with
  | zero => exact ⟨0, by simp [retained]⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    rw [retained, Finset.sum_range_succ, ← retained, hk]
    rcases T.keep_cases n ω with h | h
    · exact ⟨k, by simp [h]⟩
    · exact ⟨k+1, by simp [h]⟩

/-- The allowance is the sum over retained pairs. It may be enlarged at
inspection to cover transfer to the current target. -/
def passes (T : Trials μ F) (δ : ℝ) (allowance : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Prop :=
  0 < retained T n ω ∧
  retained T n ω * radius δ (retained T n ω) + allowance n ω < rawScore T n ω

omit [IsProbabilityMeasure μ] in
theorem false_forces_miss (T : Trials μ F) {δ : ℝ} {β : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : passes T δ β n ω) {d : ℝ} (hd : d ≤ 0)
    (ht : meanScore T n ω ≤ retained T n ω*d + β n ω) :
    ω ∈ ⋃ i, missed T δ i := by
  obtain ⟨k, hk⟩ := natural_count T n ω
  rcases k with _ | k
  · have := h.1
    simp [hk] at this
  · rw [Nat.cast_add, Nat.cast_one] at hk
    refine mem_iUnion.mpr ⟨k, n, hk, ?_⟩
    rw [← hk, score_eq]
    exact le_trans (by linarith [h.2, mul_nonpos_of_nonneg_of_nonpos h.1.le hd]) (le_abs_self _)

omit [IsProbabilityMeasure μ] in
theorem sufficient_effect (T : Trials μ F) {δ : ℝ} {β : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hn : 0 < retained T n ω) {d : ℝ}
    (ht : retained T n ω*d - β n ω ≤ meanScore T n ω)
    (hd : 2 * (retained T n ω * radius δ (retained T n ω) + β n ω) <
      retained T n ω*d)
    (hc : |centeredScore T n ω| ≤ retained T n ω * radius δ (retained T n ω)) :
    passes T δ β n ω := by
  rw [score_eq, abs_le] at hc
  exact ⟨hn, by linarith⟩

/-- One-sided transfer only needs to hold up to the false decision
on the physical coverage event. No post-selection conditional law enters. -/
theorem false_admission {ι : Type*} [Fintype ι] (T : ι → Trials μ F)
    {δ κ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hk : Fintype.card ι * δ ≤ κ)
    (E C : Set Ω) (β : ι → ℕ → Ω → ℝ)
    (h : ∀ ω ∈ E ∩ C, ∃ i n d, passes (T i) δ (β i) n ω ∧ d ≤ 0 ∧
      meanScore (T i) n ω ≤ retained (T i) n ω * d + β i n ω) :
    μ.real (E ∩ C) ≤ κ := by
  let B := fun i => ⋃ k, missed (T i) δ k
  have he : E ∩ C ⊆ ⋃ i, B i := by
    intro ω hω
    obtain ⟨i,n,d,hp,hz,ht⟩ := h ω hω
    exact mem_iUnion.mpr ⟨i, false_forces_miss (T i) hp hz ht⟩
  refine (measureReal_mono he).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => coverage (T i) hδ hd).trans
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end RenewableSelfRevision.Learning
