import RenewableSelfRevision.Perron.Crossing

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Filter Finset Real Markov Markov.Law Block
open scoped Topology Classical
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S]
  (Q : Law S A) (Y : S → A → ℝ) (o : S)

/-- Uniform for all horizons whose length exceeds c times the threshold. -/
theorem fast_crossing {c : ℝ} (hc : 0 < c) (hm : 1/c < Q.mean o (Q.row Y)) :
    ∀ᶠ B : ℝ in atTop, ∀ n : ℕ, c*B ≤ n → ∀ i, (1:ℝ)/2 ≤ hit Q Y i B n := by
  obtain ⟨C,d,hC,hd,h⟩ := (ofLaw Q).rare_low_current Y o (r := 1/c) (by rwa [localMean_ofLaw])
  have ht : Tendsto (fun B : ℝ => C * exp (-(d*c)*B)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (mul_pos hd hc))).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with B hB
  intro n hn i
  let F := (histories A n).filter (fun w => ¬ crossing Q Y i B w)
  have he : Q.probability n i (fun w => ¬ crossing Q Y i B w) ≤ C * exp (-d*n) := by
    rw [probability_sum]
    have hr := h i n F (fun w hw => (mem_histories ..).mp (mem_filter.mp hw).1)
    simp only [root_ofLaw,law_ofLaw,weight_ofLaw,one_pow,mul_one] at hr
    refine le_trans (le_of_eq ?_) (hr ?_)
    · apply sum_congr _ (fun _ _ => rfl)
      ext w
      simp [F]
    intro w hw _
    have hz : Q.accumulated Y i w ≤ B := le_of_not_gt (fun h' =>
      (mem_filter.mp hw).2 (crossing_end Q Y i B w h'))
    refine hz.trans ?_
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hc,mul_comm]
    exact hn
  rw [probability_compl] at he
  have hh : C * exp (-d*n) ≤ C * exp (-(d*c)*B) := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hn hd.le])
  unfold hit
  linarith

theorem crossing_lower {t K c : ℝ} (ht : 0 < t)
    (hz : (shifted Q Y t).eigen.root = 1) (hk : ∀ i a, Y i a ≤ K) (hc : 0 < c)
    (hm : 1/c < (shifted Q Y t).localMean Y o) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ B : ℝ in atTop, ∀ n : ℕ, c*B ≤ n →
      ∀ i, a * exp (-t*B) ≤ hit Q Y i B n := by
  let D := (shifted Q Y t).distortion
  have hd : 0 < D := zero_lt_one.trans_le (shifted Q Y t).distortion_ge
  have hh := fast_crossing (shifted Q Y t).eigen.law Y o hc hm
  refine ⟨(1/2)/(D * exp (t*K)),by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop (-K)] with B hB hK
  intro n hn i
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm,mul_comm (hit _ _ _ _ _)]
  exact (mul_le_mul_of_nonneg_left (hB n hn i) (exp_pos _).le).trans
    (stopped_bounds Q Y ht hz hk n i hK).1

theorem upper_hit {t K : ℝ} (ht : 0 < t) (hz : (shifted Q Y t).eigen.root = 1)
    (hk : ∀ i a, Y i a ≤ K) {B : ℝ} (hb : -K ≤ B) (n : ℕ) (i : S) :
    hit Q Y i B n ≤ (shifted Q Y t).distortion * exp (-t*B) :=
  (stopped_bounds Q Y ht hz hk n i hb).2

end RenewableSelfRevision.Perron
