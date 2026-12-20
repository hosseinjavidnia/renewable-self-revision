import RenewableSelfRevision.Learning.Hoeffding

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}

/-- Past information before attempt i is F i. The variable keep is one for
scored pairs, zero for all other outcomes including incomplete attempts.
The centring equality uses the conditional mean among scored pairs. -/
structure Trials (μ : Measure Ω) (F : Filtration ℕ m) where
  mark : ℕ → Ω → ℝ
  mean : ℕ → Ω → ℝ
  keep : ℕ → Ω → ℝ
  mark_bound : ∀ i ω, |mark i ω| ≤ 1
  mean_bound : ∀ i ω, |mean i ω| ≤ 1
  keep_cases : ∀ i ω, keep i ω = 0 ∨ keep i ω = 1
  observed : ∀ i, Measurable[F (i+1)] (mark i)
  expected : ∀ i, Measurable[F i] (mean i)
  completion : ∀ i, Measurable[F (i+1)] (keep i)
  centered : ∀ i, ∀ A : Set Ω, MeasurableSet[F i] A →
    ∀ H : Ω → ℝ, Measurable[F i] H → (∃ B : ℝ, ∀ ω, |H ω| ≤ B) →
    ∫ ω in A, H ω * (keep i ω * (mark i ω - mean i ω)) ∂μ = 0

def retained (T : Trials μ F) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, T.keep i ω

def increment (T : Trials μ F) (i : ℕ) (ω : Ω) :=
  T.keep i ω * (T.mark i ω - T.mean i ω)

def centeredScore (T : Trials μ F) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, increment T i ω

def capital (T : Trials μ F) (z : ℝ) (n : ℕ) (ω : Ω) :=
  exp (z * centeredScore T n ω - retained T n ω * z^2/2)

def stake (T : Trials μ F) (z : ℝ) (n : ℕ) (ω : Ω) :=
  capital T z n ω * chordSlope z (T.mean n ω)

theorem increment_measurable (T : Trials μ F) (i : ℕ) : Measurable[F (i+1)] (increment T i) :=
  (T.completion i).mul ((T.observed i).sub ((T.expected i).mono (F.mono (Nat.le_succ i)) le_rfl))

theorem increment_bound (T : Trials μ F) (n : ℕ) (ω : Ω) :
    |increment T n ω| ≤ 2 := by
  unfold increment
  rcases T.keep_cases n ω with h | h
  · norm_num [h]
  rw [h, one_mul]
  exact (abs_sub _ _).trans (by linarith [T.mark_bound n ω, T.mean_bound n ω])

theorem centered_measurable (T : Trials μ F) (n : ℕ) : Measurable[F n] (centeredScore T n) := by
  unfold centeredScore
  exact Finset.measurable_sum _ fun i hi =>
    (increment_measurable T i).mono (F.mono (Finset.mem_range.mp hi)) le_rfl

theorem retained_measurable (T : Trials μ F) (n : ℕ) : Measurable[F n] (retained T n) := by
  unfold retained
  exact Finset.measurable_sum _ fun i hi =>
    (T.completion i).mono (F.mono (Finset.mem_range.mp hi)) le_rfl

theorem capital_measurable (T : Trials μ F) (z : ℝ) (n : ℕ) : Measurable[F n] (capital T z n) :=
  ((measurable_const.mul (centered_measurable T n)).sub
    (((retained_measurable T n).mul measurable_const).div_const 2)).exp

theorem stake_measurable (T : Trials μ F) (z : ℝ) (n : ℕ) : Measurable[F n] (stake T z n) := by
  exact (capital_measurable T z n).mul (((((measurable_const.mul
    (measurable_const.sub (T.expected n))).sub measurable_const).exp).sub
    (((measurable_const.mul (measurable_const.sub (T.expected n))).sub
      measurable_const).exp)).div_const 2)

theorem retained_nonneg (T : Trials μ F) (n : ℕ) (ω : Ω) : 0 ≤ retained T n ω := by
  exact Finset.sum_nonneg fun i _ => by rcases T.keep_cases i ω with h | h <;> simp [h]

theorem centered_bound (T : Trials μ F) (n : ℕ) (ω : Ω) :
    |centeredScore T n ω| ≤ retained T n ω * 2 := by
  unfold centeredScore retained
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rcases T.keep_cases i ω with h | h
  · simp [increment, h]
  · simpa only [h, one_mul] using increment_bound T i ω

theorem capital_bound (T : Trials μ F) (z : ℝ) (n : ℕ) (ω : Ω) :
    |capital T z n ω| ≤ exp (|z| * (n * 2)) := by
  have hn : retained T n ω ≤ n := by
    have hh := Finset.sum_le_sum (s := Finset.range n) (f := fun i => T.keep i ω)
      (g := fun _ => (1:ℝ)) fun i _ => by rcases T.keep_cases i ω with h | h <;> simp [h]
    simpa [retained] using hh
  have hz : 0 ≤ retained T n ω * z^2/2 := by have := retained_nonneg T n ω; positivity
  rw [capital, abs_exp, exp_le_exp]
  apply (sub_le_self _ hz).trans
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((centered_bound T n ω).trans (by linarith)) (abs_nonneg _)

theorem stake_bound (T : Trials μ F) (z : ℝ) (n : ℕ) (ω : Ω) :
    |stake T z n ω| ≤ exp (|z| * (n * 2)) * exp (|z| * 2) := by
  rw [stake, abs_mul]
  exact mul_le_mul (capital_bound T z n ω) (slope_bound (T.mean_bound n ω) z)
    (abs_nonneg _) (exp_pos _).le


theorem attempt_update (T : Trials μ F) (z : ℝ) (n : ℕ) (ω : Ω) :
    capital T z (n+1) ω ≤ capital T z n ω + stake T z n ω * increment T n ω := by
  have he : capital T z (n+1) ω = capital T z n ω *
      exp (z * increment T n ω - T.keep n ω * z^2/2) := by
    unfold capital retained centeredScore
    rw [← exp_add, Finset.sum_range_succ, Finset.sum_range_succ]
    congr 1
    ring
  rw [he, stake, mul_assoc (capital T z n ω), ← mul_one_add]
  rcases T.keep_cases n ω with h | h
  · simp [increment, h]
  · simp only [increment, h, one_mul]
    exact mul_le_mul_of_nonneg_left
      (hoeffding_chord (T.mean_bound n ω) (T.mark_bound n ω) z) (exp_pos _).le

variable [IsProbabilityMeasure μ]

theorem capital_integrable (T : Trials μ F) (z : ℝ) (n : ℕ) :
    Integrable (capital T z n) μ := by
  exact Integrable.of_bound ((capital_measurable T z n).mono (F.le n) le_rfl).aestronglyMeasurable
    _ (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact capital_bound T z n ω)

theorem weighted_integrable (T : Trials μ F) (z : ℝ) (n : ℕ) :
    Integrable (fun ω => stake T z n ω * increment T n ω) μ := by
  refine Integrable.of_bound (((stake_measurable T z n).mono (F.le n) le_rfl).mul
    ((increment_measurable T n).mono (F.le (n+1)) le_rfl)).aestronglyMeasurable
    (exp (|z| * (n * 2)) * exp (|z| * 2) * 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (stake_bound T z n ω) (increment_bound T n ω) (abs_nonneg _) (by positivity)

theorem trials_supermartingale (T : Trials μ F) (z : ℝ) : Supermartingale (capital T z) F μ := by
  refine supermartingale_of_setIntegral_succ_le
    (fun n => (capital_measurable T z n).stronglyMeasurable) (capital_integrable T z) ?_
  intro n A hA
  have h1 := (capital_integrable T z n).integrableOn (s := A)
  have h2 := (weighted_integrable T z n).integrableOn (s := A)
  apply (integral_mono (capital_integrable T z (n+1)).integrableOn (h1.add h2)
    (attempt_update T z n)).trans
  rw [integral_add' h1 h2]
  have hh : ∫ ω in A, stake T z n ω * increment T n ω ∂μ = 0 :=
    T.centered n A hA _ (stake_measurable T z n) ⟨_, stake_bound T z n⟩
  rw [hh, add_zero]

theorem trial_crossing (T : Trials μ F) (z : ℝ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ n, a ≤ capital T z n ω} ≤ 1/a := by
  refine ville_nat (trials_supermartingale T z) ha (fun _ _ => (exp_pos _).le) ?_
  simp [capital, centeredScore, retained, integral_const, measureReal_univ_eq_one]

end RenewableSelfRevision.Learning

