import RenewableSelfRevision.Predictor.Binary
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Predictor MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α n r : ℝ}

/-- The candidate uses a disjoint future stream. This upper confidence bound is
for the average conditional risk of the outcomes retained on that stream. -/
def rad (α n : ℝ) := sqrt (log (π^2*n^2/(6*α))/(2*n))

theorem rad_zero (ha : 0 < α) : Tendsto (fun n : ℕ => rad α n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (log (π^2/(6*α))/2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => log (π^2*n^2/(6*α))/(2*n)) atTop (𝓝 0) := by
    refine (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using h2.add h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_right_comm,log_mul (by positivity) (by positivity),log_pow]
    simp
    ring
  simpa [rad] using h3.sqrt

variable [IsProbabilityMeasure μ]

theorem lower_tail (T : Trials μ F) (hr : 0 ≤ r) (n : ℝ) :
    μ.real {ω | ∃ k, retained T k ω = n ∧ centeredScore T k ω ≤ -2*n*r} ≤
      1/exp (2*n*r^2) := by
  refine (measureReal_mono ?_).trans (trial_crossing T (-2*r) (exp_pos _))
  rintro ω ⟨k,hk,h⟩
  refine ⟨k,?_⟩
  rw [capital,hk]
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h hr])

def breach (T : Trials μ F) (α : ℝ) (i : ℕ) :=
  {ω | ∃ k, retained T k ω = i+1 ∧
    centeredScore T k ω ≤ -2*((i:ℝ)+1)*rad α (i+1)}

theorem validation (T : Trials μ F) (ha : 0 < α) (ha' : α ≤ 1) :
    μ.real (⋃ i, breach T α i) ≤ α := by
  let c := 6*α/π^2
  have hs : HasSum (fun i : ℕ => 1/((i:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have he (n : ℕ) : ∑ i ∈ range n, c * (1/((i:ℝ)+1)^2) ≤ α := by
    have hc : 0 < c := by unfold c;positivity
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left ((hs.summable.sum_le_tsum _ (by intros; positivity)
      ).trans_eq hs.tsum_eq) hc.le).trans_eq (by unfold c;field_simp)
  apply spending _ _ _ he
  intro i
  let n := (i:ℝ)+1
  have hn : 1 ≤ n := by unfold n;simp
  have hp : 0 < n := by linarith
  have hl : 0 ≤ log (π^2*n^2/(6*α)) := by
    rw [log_nonneg_iff (by positivity)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left
      (show 1 ≤ n^2 by nlinarith) (sq_nonneg π)]
  refine (lower_tail T (r:=rad α n) (sqrt_nonneg _) n).trans_eq ?_
  unfold rad
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity),exp_log (by positivity)]
  unfold c n
  field_simp

theorem validate (T : Predictor.Assay μ F) (ha : 0 < α) (ha' : α ≤ 1) :
    μ.real {ω | ∃ k, 0 < count T k ω ∧
      empirical T k ω + rad α (count T k ω) < average T k ω} ≤ α := by
  refine (measureReal_mono ?_).trans (validation T.lift ha ha')
  rintro ω ⟨k,hk,h⟩
  obtain ⟨i,hi⟩ := natural_count T.lift k ω
  rcases i with _|i
  · simp [count,hi] at hk
  rw [Nat.cast_succ] at hi
  refine mem_iUnion.mpr ⟨i,k,hi,?_⟩
  rw [←hi,score_identity T k ω hk,←count]
  nlinarith [mul_lt_mul_of_pos_left h hk]

end RenewableSelfRevision.JointLearning

