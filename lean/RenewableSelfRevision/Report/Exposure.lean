import RenewableSelfRevision.Report.Threshold
import RenewableSelfRevision.JointLearning.Coupling

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Learning MeasureTheory JointLearning

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]

theorem fixed_validation (T : Trials μ F) {α n : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hn : 2 ≤ n) :
    μ.real {ω | ∃ k, retained T k ω = n ∧ 2*n*rad α n ≤ |centeredScore T k ω|} ≤ α := by
  have hp : 0 < n := by linarith
  have hh : 12 ≤ π^2*n^2 := by
    have hc := mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2)
      (pow_le_pow_left₀ (by norm_num) hn 2) (by norm_num) (sq_nonneg _)
    linarith
  have he : 0 ≤ log (π^2*n^2/(6*α)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := attained_bound T n (2*rad α n) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [show n*(2*rad α n)^2/2=log (π^2*n^2/(6*α)) by
    rw [rad,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp, Real.exp_log (by positivity),show n*(2*rad α n)=2*n*rad α n by ring] at hb
  refine hb.trans ?_
  field_simp
  linarith

theorem reached_bound {s b : ℝ} (hs : 0 ≤ s) (hu : s < 1) (hb : 0 ≤ b) (N : ℕ)
    (f : ℕ → ℝ) (hf : ∀ i, f i ≤ s^i*b) :
    ∑ i ∈ range N, f i ≤ b/(1-s) := by
  refine (sum_le_sum (s:=range N) fun i _ => hf i).trans ?_
  rw [← sum_mul,geom_sum_eq (by linarith),div_mul_eq_mul_div]
  rw [show s^N-1=-(1-s^N) by ring, show s-1=-(1-s) by ring,neg_mul,neg_div,div_neg,neg_neg]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (pow_nonneg hs N) hb])
    (by linarith)

theorem reached_arithmetic :
    let e : ℝ := 1/10^7
    let s := 1-e/256
    let η := (0.0005:ℝ)
    let b := min (η*(1-s)/4) (e/32)
    b = 1/20480000000000 ∧ 2*(η/4+b/(1-s)) = 0.0005 ∧ e < 0.00005 := by
  norm_num

theorem powered {f : ℕ → ℝ} {a s : ℝ} (ha : a ≤ f 0) (hs : 0 ≤ s)
    (h : ∀ i, f i*s ≤ f (i+1)) (n : ℕ) :
    a*s^n ≤ f n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih hs).trans (h n)

theorem commissioned {f : ℕ → ℝ} {a : ℝ} (h₀ : f 0 ≤ 1)
    (h : ∀ i, f (i+1) ≤ f i*0.51)
    (he : 1-0.0001-f 18-0.0005/4 ≤ a) : 1-0.0001-0.51^18-0.0005/4 ≤ a := by
  have hh : ∀ i, f i ≤ 0.51^i := by
    intro i
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ]
      exact (h i).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  linarith [hh 18]

theorem exposure_bound {d b ε : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (he : 0 < ε)
    (h : 2*d < b*ε) (hd' : d ≤ 1/2) :
    extra b d < ε := by
  have hl := (ring_error hd).2
  have hf : 1/2 ≤ exp (-d) := by linarith
  have hg := mul_le_mul_of_nonneg_right hf hb.le
  have h₀ := (ring_error hd).1
  unfold extra
  rw [div_lt_iff₀ (by positivity)]
  have hh : b/2 ≤ exp (-d)*b+(1-exp (-d)) := by linarith
  linarith [mul_le_mul_of_nonneg_left hh he.le]

theorem scale_separation : (10^205:ℕ)+200+390+1000+100+1 < 10^220 ∧
    10^5*10^196 < (10^205:ℕ) := by decide


theorem exponents (u v w : ℕ) (h : u+v+1 ≤ w) :
    2/(10:ℝ)^w < 1/10^u * (1/10^v) := by
  rw [div_mul_div_comm,one_mul,← pow_add]
  have hh : (10:ℝ)^(u+v+1) ≤ 10^w := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hh
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ)<10^(u+v) by positivity]

theorem astronomical {d b : ℝ} (hd : 0 ≤ d)
    (hu : d ≤ 1/(10:ℝ)^((10^220:ℕ)-200))
    (hb : 1/(10:ℝ)^(10^205:ℕ) ≤ b) :
    extra b d < 1/(10:ℝ)^(390+1000+100:ℕ) := by
  have hp := exponents (10^205) (390+1000+100) (10^220-200) (by decide)
  have hc : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hh : (1:ℝ)/(10:ℝ)^((10^220:ℕ)-200) ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (show (2:ℝ) ≤ 10^1 by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide)))
  apply exposure_bound hd hc (by positivity) _ (hu.trans hh)
  have hx := mul_le_mul_of_nonneg_right hb
    (show (0:ℝ) ≤ 1/(10:ℝ)^(390+1000+100:ℕ) by positivity)
  refine lt_of_le_of_lt ?_ (hp.trans_le hx)
  exact (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by rw [mul_one_div])

end RenewableSelfRevision.Report
