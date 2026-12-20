import RenewableSelfRevision.Predictor.Uniform
import RenewableSelfRevision.Learning.Access
import RenewableSelfRevision.Learning.Calibration

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open RenewableSelfRevision.Learning RenewableSelfRevision.Predictor
noncomputable section
namespace RenewableSelfRevision.Hardware

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

/-- The signed coordinate x encodes the whole physical unit interval by
(x+1)/2, including nonbinary values. Attempt a has index a-1 in the array. -/
def start (T : Trials μ F) (a : ℕ) : Trials μ F where
  mark := T.mark
  mean := T.mean
  keep i := if a ≤ i+1 then T.keep i else 0
  mark_bound := T.mark_bound
  mean_bound := T.mean_bound
  keep_cases i ω := by split <;> [apply T.keep_cases; exact Or.inl rfl]
  observed := T.observed
  expected := T.expected
  completion i := by split <;> [apply T.completion;exact measurable_const]
  centered i A hA H hH hB := by
    by_cases h : a ≤ i+1
    · simpa only [if_pos h] using T.centered i A hA H hH hB
    simp [h]

def read (T : Trials μ F) (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range n, T.keep i ω*((f i ω + 1)/2)) / retained T n ω

theorem encoded {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |2*x-1| ≤ 1 ∧ (2*x-1+1)/2 = x := by
  obtain ⟨hl,hu⟩ := h
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by ring⟩

theorem identity (T : Trials μ F) (n : ℕ) (ω : Ω) :
    read T T.mark n ω - read T T.mean n ω =
      (rawScore T n ω / retained T n ω - meanScore T n ω / retained T n ω)/2 := by
  simp only [read,rawScore,meanScore,←sub_div,←Finset.sum_sub_distrib]
  rw [div_right_comm]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [IsProbabilityMeasure μ] {I : Type*} [Fintype I]

def missedFrom (T : Trials μ F) (δ : ℝ) :=
  ⋃ a : ℕ, ⋃ i, missed (start T (a+1)) (δ/(((a:ℝ)+1)*(a+1+1))) i

theorem countable (T : Trials μ F) {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1) :
    μ.real (missedFrom T δ) ≤ δ := by
  let B (i : ℕ) := δ/((i:ℝ)+1)
  apply spending _ (fun i => B i - B (i+1))
  · intro a
    have ha : 1 ≤ ((a:ℝ)+1)*(a+1+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) a]
    refine (coverage (start T (a+1)) (by positivity)
      ((div_le_one (by positivity)).mpr (he.trans ha))).trans_eq ?_
    unfold B
    push_cast
    field_simp
    ring
  intro n
  rw [Finset.sum_range_sub']
  simp [B]
  positivity

theorem windows (T : I → Trials μ F) {η J : ℝ}
    (hη : η ∈ Ioc (0:ℝ) 1) (hj : 1 ≤ J) (hi : (Fintype.card I : ℝ) ≤ J) :
    ∃ B : Set Ω, μ.real B ≤ η ∧ ∀ ω ∉ B, ∀ i a k, 0 < a →
      let X := start (T i) a
      0 < retained X k ω → |read X X.mark k ω - read X X.mean k ω| ≤
        uniformRadius η J a (retained X k ω) := by
  have hp : 0 < J := by linarith
  have hd := div_pos hη.1 hp
  have he := (div_le_one hp).mpr (hη.2.trans hj)
  refine ⟨⋃ i, missedFrom (T i) (η/J), ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => countable (T i) hd he)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi hd.le).trans_eq (mul_div_cancel₀ η hp.ne')
  intro ω hω i a k ha X hX
  obtain ⟨r, hr⟩ := natural_count X k ω
  have hn : 0 < r := by exact_mod_cast (show (0:ℝ) < r by rwa [←hr])
  have hm : ω ∉ allMisses (fun _ : Unit => X) (fun _ => η/J/((a:ℝ)*(a+1))) := by
    intro hm
    obtain ⟨_,hm⟩ := mem_iUnion.mp hm
    cases a with
    | zero => omega
    | succ a =>
      apply hω
      refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨a,?_⟩⟩
      simpa only [X,Nat.cast_succ] using hm
  have h := accurate_when_reached (fun _ : Unit => X) _ r hn ω hm () k hr
  rw [identity,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num),hr,mul_comm,
    ←radius_half]
  exact h.le


omit [IsProbabilityMeasure μ] in
theorem transfer (T : Trials μ F) (n : ℕ) (ω : Ω) (q : ℝ)
    {r : ℝ} (h : |read T T.mark n ω - read T T.mean n ω| ≤ r) :
    |read T T.mark n ω - q| ≤ r +
      (∑ i ∈ Finset.range n, T.keep i ω * |(T.mean i ω+1)/2 - q|) / retained T n ω +
        (if retained T n ω = 0 then |q| else 0) := by
  by_cases hp : retained T n ω = 0
  · simp only [hp,div_zero,add_zero,if_pos]
    simpa [read,hp] using (le_add_of_nonneg_left (le_trans (abs_nonneg _) h) : |q| ≤ r + |q|)
  rw [if_neg hp,add_zero]
  refine (abs_sub_le _ (read T T.mean n ω) _).trans (add_le_add h ?_)
  have e : read T T.mean n ω - q =
      (∑ i ∈ Finset.range n, T.keep i ω*((T.mean i ω + 1)/2-q))/retained T n ω := by
    simp only [read,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sub_div]
    rw [show (∑ i ∈ Finset.range n, T.keep i ω) = retained T n ω from rfl, mul_div_cancel_left₀ q hp]
  rw [e,abs_div,abs_of_nonneg (retained_nonneg T n ω)]
  apply div_le_div_of_nonneg_right _ (retained_nonneg T n ω)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ T.keep i ω by rcases T.keep_cases i ω with g|g <;> simp [g])]

end RenewableSelfRevision.Hardware
