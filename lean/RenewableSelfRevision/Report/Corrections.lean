import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

def correction (x : ℝ) :=
  (1/12)*x^1 +
  (-1/360)*x^3 +
  (1/1260)*x^5 +
  (-1/1680)*x^7 +
  (1/1188)*x^9 +
  (-691/360360)*x^11 +
  (1/156)*x^13 +
  (-3617/122400)*x^15 +
  (43867/244188)*x^17 +
  (-174611/125400)*x^19

def logTerms (z : ℝ) :=
  (1/3)*z^2 +
  (1/5)*z^4 +
  (1/7)*z^6 +
  (1/9)*z^8 +
  (1/11)*z^10 +
  (1/13)*z^12 +
  (1/15)*z^14 +
  (1/17)*z^16 +
  (1/19)*z^18 +
  (1/21)*z^20

def residual (z : ℝ) :=
  (3541588235/3)*z^0 +
  (113321876212892/6825)*z^2 +
  (4544373258394043/61425)*z^4 +
  (641053019644336/4725)*z^6 +
  (3547376257528748/32175)*z^8 +
  (150281607855668192/3828825)*z^10 +
  (1014042359265404/182325)*z^12 +
  (53153422487542768/218243025)*z^14 +
  (308343103478078/218243025)*z^16 +
  (2207160/1001)*z^18 +
  (-1996486/1001)*z^20 +
  (65675152/45045)*z^22 +
  (-5501524/6435)*z^24 +
  (1985408/5005)*z^26 +
  (-3305332/23205)*z^28 +
  (68176/1785)*z^30 +
  (-857/119)*z^32 +
  (340/399)*z^34 +
  (-1/21)*z^36

set_option maxHeartbeats 6000000 in
theorem decomposition {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    (1-z^2)^19 * (logTerms z -
      (correction (2*z/(1-z)) - correction (2*z/(1+z)))) = z^22*residual z := by
  have hp : 0 < 1-z := by linarith
  have hq : 0 < 1+z := by linarith
  have join (j : ℕ) (hj : j ≤ 19) (c : ℝ) :
      (1-z^2)^19*(c*((2*z/(1-z))^j - (2*z/(1+z))^j)) =
        c*(2*z)^j * ((1+z)^j-(1-z)^j) * (1-z^2)^(19-j) := by
    conv_lhs =>
      lhs; rw [← Nat.add_sub_of_le hj, pow_add]
      lhs; rw [show 1-z^2=(1-z)*(1+z) by ring,mul_pow]
    rw [div_pow,div_pow]
    field_simp
  have he : correction (2*z/(1-z))-correction (2*z/(1+z)) =
      (1/12)*((2*z/(1-z))^1-(2*z/(1+z))^1) +
      (-1/360)*((2*z/(1-z))^3-(2*z/(1+z))^3) +
      (1/1260)*((2*z/(1-z))^5-(2*z/(1+z))^5) +
      (-1/1680)*((2*z/(1-z))^7-(2*z/(1+z))^7) +
      (1/1188)*((2*z/(1-z))^9-(2*z/(1+z))^9) +
      (-691/360360)*((2*z/(1-z))^11-(2*z/(1+z))^11) +
      (1/156)*((2*z/(1-z))^13-(2*z/(1+z))^13) +
      (-3617/122400)*((2*z/(1-z))^15-(2*z/(1+z))^15) +
      (43867/244188)*((2*z/(1-z))^17-(2*z/(1+z))^17) +
      (-174611/125400)*((2*z/(1-z))^19-(2*z/(1+z))^19) := by
    unfold correction
    ring
  rw [he,mul_sub]
  conv_lhs =>
    rhs
    simp only [mul_add]
  rw [join 1 (by decide),
    join 3 (by decide),
    join 5 (by decide),
    join 7 (by decide),
    join 9 (by decide),
    join 11 (by decide),
    join 13 (by decide),
    join 15 (by decide),
    join 17 (by decide),
    join 19 (by decide)]
  unfold logTerms residual
  ring

set_option maxHeartbeats 1500000 in
theorem residual_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    |residual z| ≤ 400000000000 := by
  have he (c : ℝ) (k : ℕ) : |c*z^k| ≤ |c| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz hu)
  have both {a b s t : ℝ} (h : |a| ≤ s) (h' : |b| ≤ t) : |a+b| ≤ s+t :=
    (abs_add_le a b).trans (add_le_add h h')
  have hh := both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both ((he (3541588235/3) 0))
    (he (113321876212892/6825) 2))
    (he (4544373258394043/61425) 4))
    (he (641053019644336/4725) 6))
    (he (3547376257528748/32175) 8))
    (he (150281607855668192/3828825) 10))
    (he (1014042359265404/182325) 12))
    (he (53153422487542768/218243025) 14))
    (he (308343103478078/218243025) 16))
    (he (2207160/1001) 18))
    (he (-1996486/1001) 20))
    (he (65675152/45045) 22))
    (he (-5501524/6435) 24))
    (he (1985408/5005) 26))
    (he (-3305332/23205) 28))
    (he (68176/1785) 30))
    (he (-857/119) 32))
    (he (340/399) 34))
    (he (-1/21) 36)
  exact hh.trans (by norm_num)

theorem correction_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/100) :
    |logTerms z - (correction (2*z/(1-z)) - correction (2*z/(1+z)))|
      ≤ 800000000000*z^22 := by
  have hh : 1/2 ≤ (1-z^2)^19 := by
    have hx : z^2 ≤ 1/10000 := by nlinarith
    have hb := one_add_mul_le_pow (a:=-z^2) (by linarith) 19
    rw [← sub_eq_add_neg] at hb
    norm_num at hb
    linarith
  have ht := congrArg abs (decomposition hz (by linarith))
  rw [abs_mul, abs_mul,abs_of_nonneg (show 0 ≤ (1-z^2)^19 by linarith),
    abs_of_nonneg (pow_nonneg hz 22)] at ht
  have hx := mul_le_mul_of_nonneg_left (residual_bound hz (by linarith)) (pow_nonneg hz 22)
  apply le_of_mul_le_mul_left _ (show 0 < (1-z^2)^19 by linarith)
  rw [ht]
  linarith only [hx, mul_le_mul_of_nonneg_right hh (pow_nonneg hz 22)]

end RenewableSelfRevision.Report


