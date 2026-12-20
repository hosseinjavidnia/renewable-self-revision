import RenewableSelfRevision.Replacement.Reconstruction
import RenewableSelfRevision.Replacement.Trials
import RenewableSelfRevision.Learning.Hazard

noncomputable section
namespace RenewableSelfRevision.Replacement
open Predictor HistoricalDynamics.Descendants Real Set MeasureTheory Learning
open scoped Classical
variable {r p t T d : ℝ}

/-- n potential ticks, conditioning on the whole candidate clock but
never on future acceptance flags. Refused and dead paths stay in the
mass of paths with no successful transition. -/
theorem avoided {n : ℕ} (hp : p ∈ Icc (0:ℝ) 1) (a : ℕ → ℝ)
    (h : a 0 = 1) (hc : ∀ i < n, a i - a (i+1) ≤ p*a i) :
    (1-p)^n ≤ a n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_right (ih fun i hi => hc i (by omega))
      (sub_nonneg.mpr hp.2)
    linarith [hc n (by omega)]

theorem thinned (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : p ∈ Icc (0:ℝ) 1)
    (a : ℕ → ℕ → ℝ) (h : ∀ n, a n 0 = 1) (hu : ∀ n, a n n ≤ 1)
    (hc : ∀ n i, i < n → a n i - a n (i+1) ≤ p*a n i) :
    (∑' n, poisson (r*t) n * (1-a n n)) ≤ 1-exp (-(r*p*t)) := by
  have hh := (poisson_sum (r*t)).sub (poissonPGF (r*t) (1-p))
  rw [show r*t*(1-p-1) = -(r*p*t) by ring] at hh
  have hi (n : ℕ) := poisson_nn (mul_nonneg hr ht) n
  have hb (n : ℕ) : poisson (r*t) n * (1-a n n) ≤
      poisson (r*t) n - poisson (r*t) n * (1-p)^n := by
    linarith [mul_le_mul_of_nonneg_left (avoided hp (a n) (h n) (hc n)) (hi n)]
  have hs := hh.summable.of_nonneg_of_le (fun n =>
    mul_nonneg (hi n) (sub_nonneg.mpr (hu n))) hb
  exact (hs.tsum_le_tsum hb hh.summable).trans_eq hh.tsum_eq

def paid (T d : ℝ) (F : ℝ → ℝ) :=
  exp (-(d*T))*F T + ∫ s in (0:ℝ)..T, d*exp (-(d*s))*F s

theorem deadline (hd : 0 < d) (hp : 0 ≤ p) (hT : 0 ≤ T)
    (F : ℝ → ℝ)
    (hi : IntervalIntegrable (fun s => d*exp (-(d*s))*F s) volume 0 T)
    (hu : ∀ s ∈ Icc (0:ℝ) T, F s ≤ 1-exp (-(p*s))) :
    paid T d F ≤ p/(p+d)*(1-exp (-((p+d)*T))) := by
  have hx : 0 < d+p := by positivity
  have ha : IntervalIntegrable (fun s => d*exp (-((d+0)*s))) volume 0 T :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun s => d*exp (-((d+p)*s))) volume 0 T :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on hT hi (ha.sub hb) (fun s hs => by
    simp only [add_zero]
    rw [add_mul d p s,neg_add,exp_add]
    linarith [mul_le_mul_of_nonneg_left (hu s hs) (mul_pos hd (exp_pos (-(d*s)))).le])
  have he := add_le_add (mul_le_mul_of_nonneg_left (hu T (right_mem_Icc.mpr hT))
    (exp_pos (-(d*T))).le) hh
  refine he.trans_eq ?_
  have h₁ := repair_eq d 0 T (by positivity)
  have h₂ := repair_eq d p T hx
  unfold repair at h₁ h₂
  rw [intervalIntegral.integral_sub ha hb,h₁,h₂, add_zero, div_self hd.ne']
  rw [mul_sub, mul_one,←exp_add,←neg_add,←add_mul,add_comm p d]
  field_simp
  ring
end RenewableSelfRevision.Replacement
