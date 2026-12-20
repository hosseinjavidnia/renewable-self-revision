import RenewableSelfRevision.Markov.Characteristic

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Topology
variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)
    (X : S → A → ℝ)

omit [Fintype S] in
theorem twist_linear (t : ℝ) (f : S → ℂ) (z : ℂ) (i : S) :
    Q.twist X t (fun j => z*f j) i = z * Q.twist X t f i := by
  rw [twist,twist,mul_sum]
  exact sum_congr rfl fun a _ => by ring

omit [Fintype S] in
theorem twist_contraction (t : ℝ) {f g : S → ℂ} {e : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ e)
    (i : S) : ‖Q.twist X t f i - Q.twist X t g i‖ ≤ e := by
  unfold twist
  rw [← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ a, Q.p i a * e := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sub,← mul_sub,norm_mul,norm_mul,phase_unit,one_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Q.nn _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (Q.nn _ _)
    _ = _ := by rw [← sum_mul,Q.total,one_mul]

omit [Fintype S] in
theorem iteration_bound (t : ℝ) {f g : S → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1) {δ η : ℝ}
    (hf : ∀ i, ‖f i - g i‖ ≤ η)
    (hd : ∀ i, ‖Q.twist X t g i - z*g i‖ ≤ δ) (n : ℕ) (i : S) :
    ‖(Q.twist X t)^[n] f i - z^n * g i‖ ≤ η + n*δ := by
  induction n generalizing i with
  | zero => simpa using hf i
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    have hu := Q.twist_contraction X t (f := (Q.twist X t)^[n] f)
      (g := fun j => z^n * g j) ih i
    rw [twist_linear] at hu
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (z^n * Q.twist X t g i) _)
      (le_trans (add_le_add (d := δ) hu ?_) ?_)
    · rw [← mul_sub,norm_mul,norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) (hd i) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul δ)
    · push_cast
      linarith

def shiftSize (t : ℝ) := ∑ i, ‖(1:ℂ) - Q.shift o X t i‖

def errorSize (t : ℝ) :=
  ∑ i, ‖(Q.twist X t (Q.shift o X t) i -
      decay t (Q.sigmaSq o X) * Q.shift o X t i)/(t:ℂ)^2‖

theorem shift_tendsto : Tendsto (Q.shiftSize o X) (𝓝[>] 0) (𝓝 0) := by
  have h (i : S) (_ : i ∈ (univ : Finset S)) :
      Tendsto (fun t => ‖(1:ℂ)-Q.shift o X t i‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [shift] using ((tendsto_const_nhds (x := (1:ℂ))).sub
      (((small_t.pow 2).mul_const (Q.D o X i:ℂ)).const_add 1)).norm
  simpa only [shiftSize,sum_const_zero] using tendsto_finset_sum univ h

theorem error_tendsto (zero : ∀ i, ∑ a, Q.p i a * X i a = 0) :
    Tendsto (Q.errorSize o X) (𝓝[>] 0) (𝓝 0) := by
  simpa only [errorSize,norm_zero,sum_const_zero] using
    tendsto_finset_sum univ (fun i _ => (Q.defect_zero o X zero i).norm)

theorem characteristic_error {t : ℝ} (ht : 0 < t) (n : ℕ) (i : S) :
    ‖(Q.twist X t)^[n] (fun _ => 1) i - (decay t (Q.sigmaSq o X))^n‖ ≤
      Q.shiftSize o X t + (n*t^2)*Q.errorSize o X t + Q.shiftSize o X t := by
  let z := decay t (Q.sigmaSq o X)
  have hz : ‖z‖ ≤ 1 := decay_le (Q.sigmaSq_pos o X) t
  have hs (j : S) : ‖(1:ℂ) - Q.shift o X t j‖ ≤ Q.shiftSize o X t :=
    single_le_sum (f := fun i => ‖(1:ℂ) - Q.shift o X t i‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)
  have _he : 0 ≤ Q.errorSize o X t := sum_nonneg fun _ _ => norm_nonneg _
  have hd (j : S) : ‖Q.twist X t (Q.shift o X t) j - z*Q.shift o X t j‖ ≤
        t^2 * Q.errorSize o X t := by
    rw [mul_comm (t^2),← div_le_iff₀ (by positivity : 0 < t^2)]
    have hb := single_le_sum (s := univ)
      (f := fun i => ‖(Q.twist X t (Q.shift o X t) i - z*Q.shift o X t i)/(t:ℂ)^2‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)
    conv_lhs at hb => dsimp; rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact hb
  have hb := Q.iteration_bound X t (f := fun _ => 1) (g := Q.shift o X t) hz
    hs hd n i
  rw [← mul_assoc] at hb
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (z^n * Q.shift o X t i) _)
    (add_le_add hb ?_)
  change ‖z^n * Q.shift o X t i - z^n‖ ≤ _
  rw [show z^n * Q.shift o X t i - z^n = z^n * (Q.shift o X t i-1) by ring,
      norm_mul,norm_pow,norm_sub_rev]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz)
    (norm_nonneg _)).trans (by rw [one_mul]; exact hs i)

end RenewableSelfRevision.Markov.Law
