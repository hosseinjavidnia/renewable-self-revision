import RenewableSelfRevision.HistoricalFormation.Reach

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open Real Filter Topology

theorem logRange {x : ℝ} (hu : x ≤ 1/2) :
    -x - 2*x^2 ≤ log (1-x) ∧ log (1-x) ≤ -x := by
  have hp : 0 < 1-x := by linarith
  refine ⟨?_,by linarith [log_le_sub_one_of_pos hp]⟩
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hh
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem trial {x : ℕ → ℝ} {a : ℝ} 
    (h : Tendsto (fun n => n * x n) atTop (𝓝 a)) :
    Tendsto (fun n => 1-(1-x n)^n) atTop (𝓝 (1-exp (-a))) := by
  have hz : Tendsto x atTop (𝓝 0) := by
    refine (h.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have hu := hz.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  have he : Tendsto (fun n : ℕ => n * log (1-x n)) atTop (𝓝 (-a)) := by
    have hl := h.neg.sub ((h.mul hz).const_mul 2)
    simp only [mul_zero,sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h.neg
    · filter_upwards [hu] with n hn
      nlinarith [mul_le_mul_of_nonneg_left (logRange hn).1 (Nat.cast_nonneg (α:=ℝ) n)]
    · filter_upwards [hu] with n hn
      nlinarith [mul_le_mul_of_nonneg_left (logRange hn).2 (Nat.cast_nonneg (α:=ℝ) n)]
  refine ((tendsto_const_nhds (x:=(1:ℝ))).sub he.rexp).congr' ?_
  filter_upwards [hu] with n hn
  rw [exp_nat_mul,exp_log (by linarith : 0 < 1-x n)]

theorem many {x : ℕ → ℝ} {m : ℕ → ℕ} (hx : ∀ n, x n ≤ 1)
    (h : Tendsto (fun n => (m n:ℝ) * x n) atTop atTop) :
    Tendsto (fun n => (1-x n)^(m n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => pow_nonneg (sub_nonneg.mpr (hx i)) _) _ (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h))
  intro n
  dsimp
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hx n)) (by linarith [add_one_le_exp (-x n)]) _

theorem scarce {x b : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hu : ∀ n, x n ≤ 1)
    (hb : Tendsto b atTop atTop) (hs : ∀ᶠ n : ℕ in atTop, (n:ℝ)*x n ≤ log n - b n) :
    Tendsto (fun n : ℕ => (1-(1-x n)^(n-1))^(n-1)) atTop (𝓝 0) := by
  have ht (d : ℕ) : Tendsto (fun n : ℕ => log n ^ d / n) atTop (𝓝 0) :=
    by simpa using (tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (ht 1).eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  apply many (x := fun n => (1-x n)^(n-1)) (m := fun n => n-1)
    (fun n => pow_le_one₀ (sub_nonneg.mpr (hu n)) (by linarith [hx n]))
  have hi : Tendsto (fun n : ℕ => b n - 2*(log n^2/n)) atTop atTop := by
    refine tendsto_atTop.2 (fun t => ?_)
    filter_upwards [hb.eventually (eventually_ge_atTop (t+1)),
      (ht 2).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n h hn
    linarith
  have he := (tendsto_exp_atTop.comp hi).atTop_mul_const (by norm_num : (0:ℝ) < 1/2)
  refine tendsto_atTop_mono' _ ?_ he
  filter_upwards [hs,hl,hb.eventually (eventually_ge_atTop 0),eventually_ge_atTop 2] with n hn hl' hb' hn'
  have hn0 : 0 < (n:ℝ) := by positivity
  have h1 : x n ≤ 1/2 := by
    rw [pow_one,div_le_iff₀ hn0] at hl'
    nlinarith
  have h2 : (n:ℝ)*x n^2 ≤ log n^2/n := by
    rw [le_div_iff₀ hn0]
    nlinarith [pow_le_pow_left₀ (mul_nonneg hn0.le (hx n))
      (show (n:ℝ)*x n ≤ log n by linarith) 2]
  have hw : b n - 2*(log n^2/n) ≤ log n + n*log (1-x n) := by
    nlinarith [mul_le_mul_of_nonneg_left (logRange h1).1 hn0.le]
  have hv := exp_le_exp.mpr hw
  rw [exp_add,exp_log hn0,exp_nat_mul,exp_log (by linarith : 0 < 1-x n)] at hv
  dsimp
  calc
    _ ≤ (n:ℝ)*(1-x n)^n*(1/2) := mul_le_mul_of_nonneg_right hv (by norm_num)
    _ = ((n:ℝ)*(1/2))*(1-x n)^n := by ring
    _ ≤ _ := by
      apply mul_le_mul _ (pow_le_pow_of_le_one (sub_nonneg.mpr (hu n))
        (by linarith [hx n]) (Nat.sub_le n 1)) (by apply pow_nonneg; linarith) (by positivity)
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      linarith [show (2:ℝ) ≤ n by exact_mod_cast hn']

end RenewableSelfRevision.HistoricalFormation
