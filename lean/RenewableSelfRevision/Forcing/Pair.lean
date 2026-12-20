import RenewableSelfRevision.Forcing.Scalar

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real

theorem ratio_bias {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p+q)*bias (log (p/q)) = p-q := by
  let z := log (p/q)/2
  have he : exp z * exp z = p/q := by
    rw [←exp_add,show z+z = log (p/q) by unfold z;ring,exp_log (div_pos hp hq)]
  have he' : exp z * exp z * q = p := (eq_div_iff hq.ne').mp he
  change (p+q)*tanh z = _
  rw [tanh_eq_sinh_div_cosh,←mul_div_assoc,div_eq_iff (cosh_pos z).ne',sinh_eq,cosh_eq,
    exp_neg]
  have := exp_pos z
  field_simp
  linear_combination 2 * he'

def score (a s u : ℝ) :=
  bias a^2*u^2 - 2*price a*u + price a^2 + a^2/slope a * (s-price a)

theorem split {p q a s : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hs : s = log (p/q)) (u : ℝ) :
    p * score a s u + q * score a (-s) (-u) =
      (p+q)*((bias a*u-a*bias s)^2+a^2/slope a*(gap a s-gap a a)) := by
  have h : (p+q)*bias s = p-q := by rw [hs,ratio_bias hp hq]
  simp only [score,gap,price]
  have ht := slope_pos ha
  field_simp
  linear_combination (2*a*bias a*u*slope a-a^2*s)*h

theorem pair {p q a s : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hs : s = log (p/q)) (u : ℝ) :
    0 ≤ p * score a s u + q * score a (-s) (-u) ∧
    (p * score a s u + q * score a (-s) (-u) = 0 → |s| = a) := by
  rw [split ha hp hq hs]
  have hg := sub_nonneg.mpr (tangent ha s).1
  have ht := slope_pos ha
  refine ⟨by positivity,?_⟩
  intro h
  by_contra hn
  have hlt : 0 < gap a s-gap a a :=
    sub_pos.mpr ((tangent ha s).1.lt_of_ne (mt (tangent ha s).2.mp hn))
  exact (show 0 < (p+q)*((bias a*u-a*bias s)^2+a^2/slope a*(gap a s-gap a a))
    by positivity).ne' h

end RenewableSelfRevision.Forcing
