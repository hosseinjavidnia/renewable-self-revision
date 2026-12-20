import RenewableSelfRevision.HistoricalFormation.Mode
import RenewableSelfRevision.HistoricalFormation.Orbit

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Filter Real Topology Finset

def coordinate (k h q r x y s : ℝ) :=
  exp (k*s) * (cosh (r*s)*x + sinh (r*s)*((h*x+q*y)/r))

theorem start (k h q r x y : ℝ) : coordinate k h q r x y 0 = x := by simp [coordinate]

theorem halfFlow {h q p r : ℝ} (k x y s : ℝ) (hr : 0 < r) (he : r^2=h^2+q*p) :
    HasDerivAt (coordinate k h q r x y)
      ((k+h)*coordinate k h q r x y s + q*coordinate k (-h) p r y x s) s := by
  have hh (c : ℝ) : HasDerivAt (fun z => c*z) c s := by
    simpa using (hasDerivAt_id' s).const_mul c
  have hd := (hh k).exp.mul
    ((((hasDerivAt_cosh (r*s)).comp s (hh r)).mul_const x).add
      (((hasDerivAt_sinh (r*s)).comp s (hh r)).mul_const ((h*x+q*y)/r)))
  unfold coordinate
  convert hd using 1
  simp only [Pi.add_apply,Function.comp_apply]
  field_simp
  linarith [congrArg (fun z => z*sinh (s*r)*x) he]

variable {r t c T M : ℝ} {a b s : ℕ → ℝ}

theorem logRate (hr : 0 < r) (ha : ∀ᶠ n in atTop, c ≤ a n ∧ a n ≤ M)
    (hc : 0 < c) (hT : 0 < T) (hs : ∀ n, |s n| ≤ T) :
    Tendsto (fun n : ℕ => log (r^n * a n)/(n*T+s n)) atTop (𝓝 (log r / T)) := by
  have hl : ∀ᶠ n in atTop, |log (a n)| ≤ max |log c| |log M| := by
    filter_upwards [ha] with n hn
    exact abs_le_max_abs_abs (log_le_log hc hn.1) (log_le_log (hc.trans_le hn.1) hn.2)
  have he : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hx := (vanish he hl).const_add (log r)
  have hy := (vanish he (Eventually.of_forall hs)).const_add T
  rw [add_zero] at hx hy
  refine (hx.div hy hT.ne').congr' ?_
  filter_upwards [ha,eventually_gt_atTop 0] with n hn h
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply,log_mul (by positivity) (hc.trans_le hn.1).ne',log_pow]
  field_simp

theorem band (ht : 0 ≤ t) (h : t < r) (hc : 0 < c) (ha : ∀ n, c ≤ a n ∧ a n ≤ M)
    (hb : ∀ n, |b n| ≤ M) :
    ∀ᶠ n in atTop, c/2 ≤ a n + (t/r)^n * b n ∧ a n + (t/r)^n * b n ≤ M+c/2 := by
  have hr := ht.trans_lt h
  have hv := vanish (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht hr.le)
    ((div_lt_one hr).mpr h)) (Eventually.of_forall hb)
  filter_upwards [hv.eventually_const_lt (show -c/2 < 0 by linarith),
    hv.eventually_lt_const (half_pos hc)] with n hl hu
  constructor <;> linarith [(ha n).1,(ha n).2]

theorem variantRate (ht : 0 ≤ t) (h : t < r) (hc : 0 < c)
    (ha : ∀ n, c ≤ a n ∧ a n ≤ M) (hb : ∀ n, |b n| ≤ M)
    (hT : 0 < T) (hs : ∀ n, |s n| ≤ T) :
    Tendsto (fun n : ℕ => log (component r t a b n)/(n*T+s n))
      atTop (𝓝 (log r / T)) := by
  have hr := ht.trans_lt h
  refine (logRate hr (band ht h hc ha hb) (half_pos hc) hT hs).congr (fun n => ?_)
  rw [component,div_pow,mul_add,← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hr.ne')]

theorem advantage {y z D : ℕ → ℝ} {p q : ℝ}
    (hy : ∀ᶠ n in atTop, 0 < y n) (hz : ∀ᶠ n in atTop, 0 < z n)
    (hd : ∀ n, 0 < D n) (ha : Tendsto (fun n => log (y n)/s n) atTop (𝓝 p))
    (hb : Tendsto (fun n => log (z n)/s n) atTop (𝓝 q)) :
    Tendsto (fun n => log ((y n/D n)/(z n/D n))/s n) atTop (𝓝 (p-q)) := by
  refine (ha.sub hb).congr' ?_
  filter_upwards [hy,hz] with n hn h
  rw [div_div_div_cancel_right₀ (hd n).ne', log_div hn.ne' h.ne', sub_div]

end RenewableSelfRevision.HistoricalFormation.Floquet
