import RenewableSelfRevision.Learning.Trials

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {z δ w α : ℝ}

structure Assay (μ : Measure Ω) (F : Filtration ℕ m) extends Trials μ F where
  beta : ℕ → Ω → ℝ
  beta_nn : ∀ i ω, 0 ≤ beta i ω
  beta_seen : ∀ i, Measurable[F (i+1)] (beta i)

namespace Assay
variable (T : Assay μ F)

def total (n : ℕ) (ω : Ω) :=
  ∑ i ∈ range n, T.keep i ω * (T.mark i ω - T.beta i ω)

def count := retained T.toTrials

def evidence (s k z : ℝ) := exp (z*s-k*z^2/2)

def wealth (z : ℝ) (n : ℕ) (ω : Ω) := evidence (T.total n ω) (T.count n ω) z

def Null := ∀ n, ∀ᵐ ω ∂μ, T.keep n ω = 1 → T.mean n ω ≤ T.beta n ω

theorem count_bound (n : ℕ) (ω : Ω) : T.count n ω ≤ n := by
  have hh := Finset.sum_le_sum (s := Finset.range n) (f := fun i => T.keep i ω)
    (g := fun _ => (1:ℝ)) fun i _ => by rcases T.keep_cases i ω with h | h <;> simp [h]
  simpa [retained,count] using hh

theorem total_le (n : ℕ) (ω : Ω) : T.total n ω ≤ T.count n ω := by
  unfold total count retained
  apply sum_le_sum
  intro i _
  rcases T.keep_cases i ω with h|h
  · simp [h]
  rw [h,one_mul]
  linarith [(abs_le.mp (T.mark_bound i ω)).2,T.beta_nn i ω]

theorem total_measurable (n : ℕ) : Measurable[F n] (T.total n) := by
  unfold total
  exact Finset.measurable_sum _ fun i hi =>
    ((T.completion i).mul ((T.observed i).sub (T.beta_seen i))).mono
      (F.mono (Finset.mem_range.mp hi)) le_rfl

theorem count_measurable (n : ℕ) : Measurable[F n] (T.count n) :=
  retained_measurable _ _

theorem wealth_seen (z : ℝ) (n : ℕ) : Measurable[F n] (T.wealth z n) :=
  ((measurable_const.mul (total_measurable T n)).sub
    (((T.count_measurable n).mul measurable_const).div_const 2)).exp

theorem evidence_bound {s k z : ℝ} (hs : s ≤ k) (hk : 0 ≤ k) (hz : 0 ≤ z) :
    evidence s k z ≤ exp (k/2) := by
  rw [evidence,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hs hz,mul_nonneg hk (sq_nonneg (z-1))]

theorem wealth_bound (n : ℕ) (ω : Ω) (hz : 0 ≤ z) :
    |T.wealth z n ω| ≤ exp (n/2) := by
  rw [wealth,abs_of_pos (show 0 < evidence _ _ _ from exp_pos _)]
  exact (evidence_bound (T.total_le n ω) (retained_nonneg _ n ω) hz).trans
    (exp_le_exp.mpr (by linarith [T.count_bound n ω]))

def bet (z : ℝ) (n : ℕ) (ω : Ω) := T.wealth z n ω * chordSlope z (T.mean n ω)

theorem bet_seen (z : ℝ) (n : ℕ) : Measurable[F n] (T.bet z n) :=
  (T.wealth_seen z n).mul (((((measurable_const.mul
    (measurable_const.sub (T.expected n))).sub measurable_const).exp).sub
    (((measurable_const.mul (measurable_const.sub (T.expected n))).sub
      measurable_const).exp)).div_const 2)

theorem bet_bound (n : ℕ) (ω : Ω) (hz : 0 ≤ z) :
    |T.bet z n ω| ≤ exp (n/2) * exp (|z| * 2) := by
  rw [bet,abs_mul]
  exact mul_le_mul (T.wealth_bound n ω hz) (slope_bound (T.mean_bound n ω) z)
    (abs_nonneg _) (exp_pos _).le

theorem wealth_update (h : T.Null) (hz : 0 ≤ z) (n : ℕ) : ∀ᵐ ω ∂μ,
    T.wealth z (n+1) ω ≤ T.wealth z n ω + T.bet z n ω * increment T.toTrials n ω := by
  filter_upwards [h n] with ω hω
  have he : T.wealth z (n+1) ω = T.wealth z n ω *
      exp (z*(T.keep n ω * (T.mark n ω - T.beta n ω)) - T.keep n ω*z^2/2) := by
    unfold wealth evidence total count retained
    rw [← exp_add,sum_range_succ,sum_range_succ]
    congr 1
    ring
  rw [he,bet,mul_assoc (T.wealth z n ω),←mul_one_add]
  rcases T.keep_cases n ω with hk|hk
  · simp [increment,hk]
  simp only [increment,hk,one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ T.wealth z n ω from (exp_pos _).le)
  exact (exp_le_exp.mpr ((by
    linarith [mul_le_mul_of_nonneg_left (hω hk) hz]))).trans
      (hoeffding_chord (T.mean_bound n ω) (T.mark_bound n ω) z)


variable [IsProbabilityMeasure μ]

theorem wealth_integrable (hz : 0 ≤ z) (n : ℕ) :
    Integrable (T.wealth z n) μ :=
  Integrable.of_bound ((T.wealth_seen z n).mono (F.le n) le_rfl).aestronglyMeasurable
    _ (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact T.wealth_bound n ω hz)

theorem wealth_super (h : T.Null) (hz : 0 ≤ z) :
    Supermartingale (T.wealth z) F μ := by
  refine supermartingale_of_setIntegral_succ_le
    (fun n => (T.wealth_seen z n).stronglyMeasurable) (T.wealth_integrable hz) ?_
  intro n A hA
  have h1 := (T.wealth_integrable hz n).integrableOn (s := A)
  have h2 : IntegrableOn (fun ω => T.bet z n ω * increment T.toTrials n ω) A μ := by
    refine Integrable.integrableOn (Integrable.of_bound (((T.bet_seen z n).mono (F.le n) le_rfl).mul
      ((increment_measurable T.toTrials n).mono (F.le (n+1)) le_rfl)).aestronglyMeasurable
      (exp (n/2) * exp (|z| * 2) * 2) (Eventually.of_forall fun ω => ?_))
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (T.bet_bound n ω hz) (increment_bound T.toTrials n ω)
      (abs_nonneg _) (by positivity)
  apply (integral_mono_ae (T.wealth_integrable hz (n+1)).integrableOn (h1.add h2)
    (ae_restrict_of_ae (T.wealth_update h hz n))).trans
  rw [integral_add' h1 h2]
  have hh : ∫ ω in A, T.bet z n ω * increment T.toTrials n ω ∂μ = 0 :=
    T.centered n A hA _ (T.bet_seen z n) ⟨_, fun ω => T.bet_bound n ω hz⟩
  rw [hh,add_zero]

theorem wealth_crossing (h : T.Null) (hz : 0 ≤ z) (ha : 0 < α) :
    μ.real {ω | ∃ n, 1/α ≤ T.wealth z n ω} ≤ α := by
  have hh := ville_nat (T.wealth_super h hz) (show 0 < 1/α by positivity)
    (fun _ _ => (exp_pos _).le) (by simp [wealth,evidence,total,count,retained,
      integral_const,measureReal_univ_eq_one])
  simpa using hh


end Assay
end RenewableSelfRevision.Response
