import RenewableSelfRevision.Remote.Gap

/-! No release. The ruin harmonic function on the half-line loses
at most a geometric relative error at the upper cap. -/
noncomputable section
namespace RenewableSelfRevision.Remote.Release
open Filter Real Matrix Sparse
open scoped Classical Topology

variable {B : ℕ} {a r : ℝ}

def f (k : ℕ) := 1 - ((1:ℝ)/9)^k

theorem f_pos (hB : 0 < B) : 0 < f B :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hB.ne')

theorem f_nn (B : ℕ) : 0 ≤ f B :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem f_le (B : ℕ) : f B ≤ 1 := sub_le_self _ (by positivity)

theorem subsolution (s : ℕ) (hs : s < B) :
    f B * f (s+1) ≤ f s/10 + 9*f (min B (s+2))/10 := by
  have he : f s/10 + 9*f (s+2)/10 = f (s+1) := by
    unfold f
    rw [pow_succ,pow_succ]
    ring
  by_cases hh : s+2 ≤ B
  · rw [min_eq_right hh,he]
    exact mul_le_of_le_one_left (f_nn _) (f_le _)
  rw [show B = s+1 by omega,min_eq_left (by omega)]
  have hu := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num) (n:=s)
  have hn := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/9) s
  unfold f
  rw [pow_succ]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]

theorem no_release (x : State B) (n : ℕ) :
    f (stock x) * f B ^ n ≤ success .off 0 x n := by
  induction n generalizing x with
  | zero => simpa [zero] using f_le (stock x)
  | succ n ih =>
    rw [step,pow_succ',←mul_assoc]
    have hn := pow_nonneg (f_nn B) n
    by_cases hx : 0 < stock x
    · rw [if_pos (show 0 < available .off x by simpa [available] using hx)]
      refine le_trans ?_ (mix_mono le_rfl zero_le_one (ih _) (ih _) (ih _))
      have hh : f B * f (stock x) ≤
          f (stock (carried .off x false))/10 + 9*f (stock (carried .off x true))/10 := by
        have hu : stock x ≤ B := Nat.le_of_lt_succ x.1.isLt
        have hs := subsolution (stock x-1) (B:=B) (by omega)
        rw [Nat.sub_add_cancel hx] at hs
        simpa [stock,carried] using hs
      refine le_trans (b:=(f B*f (stock x))*f B ^ n) (le_of_eq (by ring)) ?_
      refine (mul_le_mul_of_nonneg_right hh hn).trans_eq ?_
      unfold mix dry wet
      ring
    simp [available,show stock x = 0 by omega,f]
 
theorem value_bounds (hB : 0 < B) :
    f B ≤ value .off 0 (full B) ∧ value .off 0 (full B) ≤ 1 := by
  have hh := value_limit le_rfl zero_le_one .off (full B)
  constructor
  · have hs : Tendsto (nth (fun n => f B * f B ^ n)) atTop (𝓝 (f B)) := by
      have ht := funded_limit (P:=fun _ => 1) (f_pos hB) (f_pos hB) one_pos (by simp) (by simp)
      have he : funded (f B) (f B) (fun _ => 1) = fun n => f B * f B ^ n := by
        ext n
        simp [funded]
      rwa [he,mul_one] at ht
    exact le_of_tendsto_of_tendsto hs hh (Eventually.of_forall fun n =>
      rpow_le_rpow (mul_nonneg (f_nn B) (pow_nonneg (f_nn B) n)) (no_release (full B) n)
        (by positivity))
  apply le_of_tendsto hh
  exact Eventually.of_forall fun n => rpow_le_one (nonneg le_rfl zero_le_one _ _ _)
    (bounded le_rfl zero_le_one _ _ _) (by positivity)

theorem unrestricted (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun B => factor (funded a r (success .off 0 (full B)))) atTop (𝓝 r) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)).const_sub 1
  rw [sub_zero] at ht
  have hs : Tendsto (fun B => value .off 0 (full B)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun _ hb => (value_bounds hb).1)
      ((eventually_gt_atTop 0).mono fun _ hb => (value_bounds hb).2)
  simpa only [exact_value ha hr le_rfl zero_le_one,mul_one] using hs.const_mul r

end RenewableSelfRevision.Remote.Release
