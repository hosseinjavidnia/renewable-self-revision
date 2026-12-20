import RenewableSelfRevision.Predictor.Shield
import RenewableSelfRevision.Predictor.Recovery

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory

def coupon (t k : ℝ) := 1-exp (-(k*t))
def inverseRate (t y : ℝ) := -(log (1-y))/t

variable {t k y r : ℝ}

theorem coupon_range (ht : 0 < t) (hk : 0 < k) : coupon t k ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hk ht))),
    sub_lt_self _ (exp_pos _)⟩

theorem coupon_mono (ht : 0 < t) : StrictMono (coupon t) := by
  intro u v huv
  exact sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right huv ht))) _

theorem inverse_exact (ht : 0 < t) (k : ℝ) : inverseRate t (coupon t k) = k := by
  rw [inverseRate,coupon,sub_sub_cancel,log_exp,neg_neg,mul_div_cancel_right₀ _ ht.ne']

theorem inverse_mono (ht : 0 < t) {u v : ℝ} (h : u ≤ v) (hv : v < 1) :
    inverseRate t u ≤ inverseRate t v :=
  div_le_div_of_nonneg_right (neg_le_neg (log_le_log (sub_pos.mpr hv)
    (sub_le_sub_left h _))) ht.le

def rateLo (t y r : ℝ) := inverseRate t (lo y r)
def rateHi (t y r : ℝ) := inverseRate t (min (coupon t highRate) (hi y r))

theorem rate_coverage (ht : 0 < t) (hk : k ∈ Ioc (0:ℝ) highRate)
    (hy : |y-coupon t k| ≤ r) : k ∈ Icc (rateLo t y r) (rateHi t y r) := by
  have hp := coupon_range ht hk.1
  have he : lo y r ≤ coupon t k := max_le hp.1.le (by linarith [(abs_le.mp hy).2])
  have hh : coupon t k ≤ hi y r := le_min hp.2.le (by linarith [(abs_le.mp hy).1])
  have hu := (coupon_range ht (show 0 < highRate by norm_num [highRate])).2
  exact ⟨(inverse_mono ht he hp.2).trans_eq (inverse_exact ht k),
    (inverse_exact ht k).symm.trans_le (inverse_mono ht
      (le_min ((coupon_mono ht).monotone hk.2) hh) (lt_of_le_of_lt (min_le_left ..) hu))⟩

def certify (d t y r : ℝ) :=
  rateLo t y r ≤ rateHi t y r ∧ calm (rateLo t y r) (2-d) <
    shield (rateHi t y r) (2-d) (1/10) (101/1000) (201/1000)

theorem high_calibrated {d : ℝ} (ht : 0 < t) (hd : d ∈ Icc (0:ℝ) (1/4))
    (hr : 2*r < coupon t highRate - coupon t (19/100))
    (hy : |y - coupon t highRate| ≤ r) : certify d t y r := by
  have hu := coupon_range ht (show 0 < highRate by norm_num [highRate])
  have he : coupon t (19/100) ≤ lo y r :=
    le_max_of_le_right (by linarith [(abs_le.mp hy).1])
  have hl : lo y r ≤ coupon t highRate :=
    max_le hu.1.le (by linarith [(abs_le.mp hy).2])
  have hw : 19/100 ≤ rateLo t y r :=
    (inverse_exact ht _).symm.trans_le (inverse_mono ht he (hl.trans_lt hu.2))
  have hv : rateHi t y r ≤ highRate :=
    (inverse_mono ht (min_le_left _ _) hu.2).trans_eq (inverse_exact ht _)
  have hbox := rate_coverage ht (show highRate ∈ Ioc (0:ℝ) highRate by norm_num [highRate]) hy
  refine ⟨le_trans hbox.1 hbox.2,?_⟩
  rw [shield_test]
  have hw' := mul_le_mul_of_nonneg_right hw (show 0 ≤ 2-d by linarith [hd.2])
  have hv' := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ 1/10+101/1000*(2-d-1/10) by linarith [hd.2])
  unfold highRate at hv'
  linarith [hd.1,hd.2]

theorem fixed_shrinks (η J : ℝ) :
    Tendsto (fun n : ℕ => fixedRadius η J n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => log (2*J/η)/(2*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  simpa only [sqrt_zero] using hh.sqrt

theorem sliding_shrinks {η : ℝ} (he : 0 < η) :
    Tendsto (fun n : ℕ => fixedRadius η n n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => log (2/η)/(2*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hu := (tendsto_pow_log_div_mul_add_atTop 2 0 1 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := (hh.add hu).sqrt
  simp only [sqrt_zero,Function.comp_def,add_zero,pow_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [fixedRadius,show 2*(n:ℝ)/η = 2/η*n by ring,log_mul (by positivity) (by positivity),add_div]

structure Plan where
  d : ℝ
  t : ℝ
  η : ℝ
  n : ℕ
  hd : d ∈ Ioc (0:ℝ) (1/4)
  ht : t ∈ Ioo (0:ℝ) (d/3)
  he : η ∈ Ioc (0:ℝ) 1
  hn : 0 < n
  sep : 2*fixedRadius η 1 n + 2*fixedRadius η n n < coupon t highRate - coupon t lowRate
  pass : 2*fixedRadius η 1 n < coupon t highRate - coupon t (19/100)

theorem finite_plan {η d : ℝ} (ht : t ∈ Ioo (0:ℝ) (d/3)) (hd : d ∈ Ioc (0:ℝ) (1/4))
    (he : η ∈ Ioc (0:ℝ) 1) : ∃ P : Plan, P.d=d ∧ P.t=t ∧ P.η=η := by
  have hh := (fixed_shrinks η 1).const_mul 2
  have hj := hh.add ((sliding_shrinks he.1).const_mul 2)
  simp only [mul_zero,add_zero] at hh hj
  have hp := sub_pos.mpr (coupon_mono ht.1 (show lowRate < highRate by
    norm_num [lowRate,highRate]))
  have hq := sub_pos.mpr (coupon_mono ht.1 (show 19/100 < highRate by norm_num [highRate]))
  obtain ⟨n,hn,hs,h⟩ := ((eventually_gt_atTop 0).and
    ((hj.eventually (gt_mem_nhds hp)).and (hh.eventually (gt_mem_nhds hq)))).exists
  exact ⟨⟨d,t,η,n,hd,ht,he,hn,hs,h⟩,rfl,rfl,rfl⟩

theorem vital_box {k d γ : ℝ} (hk : k ∈ Icc (0:ℝ) highRate)
    (hd : d ∈ Icc (0:ℝ) 2) (hg : γ ≤ 201/1000) :
    0 < 1.85*exp (-γ-k*d)-1 := by
  have hh : exp (-(3/5)) * exp (-(1/1000)) ≤ exp (-γ-k*d) := by
    have hu := mul_le_mul hk.2 hd.2 hd.1 (by norm_num [highRate])
    unfold highRate at hu
    rw [←exp_add,exp_le_exp]
    linarith
  linarith [mul_le_mul one_hit_floor.1.le (add_one_le_exp (-(1/1000))) (by norm_num)
    (exp_pos _).le]

end RenewableSelfRevision.Predictor


