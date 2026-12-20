import RenewableSelfRevision.Report.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical

theorem old_corner :
    let v := variance 16 (1/2)
    16*(1/2:ℝ) = 8 ∧ 3 < 0.9*v ∧ v-3-1 = 0 ∧
    mass 16 (1/2) 11 < mass 16 (1/2) 8 := by
  norm_num [variance,mass, show Nat.choose 16 11 = 4368 by decide,
    show Nat.choose 16 8 = 12870 by decide]

theorem corrected_positive {v : ℝ} {t : ℕ} (h : 10 ≤ v) (ht : t < 0.9*v) :
    0 < v-t-1 := by linarith

theorem corrected_alternatives {v : ℝ} {t : ℕ} (h : 10 ≤ v) (ht : t < 0.9*v) :
    (t = 9 ∧ 10 < v ∧ v ≤ 10.03 ∧ 1499 < (t:ℝ)*(t+1)/(2*(v-t-1))) ∨
    (0.03 ≤ v-t-1 ∧ v < 700*(v-t-1)) := by
  by_cases hz : 10.03 < v ∨ t ≠ 9
  · right
    have hh : 0.03 ≤ v-t-1 := by
      by_cases hv : 10.3 ≤ v
      · linarith
      have hh' : (t:ℝ) < 10 := by linarith
      have hh'' : t < 10 := by exact_mod_cast hh'
      rcases hz with h'|h'
      · have : (t:ℝ) ≤ 9 := by exact_mod_cast (show t ≤ 9 by omega)
        linarith
      have : (t:ℝ) ≤ 8 := by exact_mod_cast (show t ≤ 8 by omega)
      linarith
    exact ⟨hh,by linarith⟩
  push Not at hz
  obtain ⟨hx,rfl⟩ := hz
  left
  norm_num at ht
  have hh : 10 < v := by linarith
  refine ⟨rfl,hh,hx,?_⟩
  norm_num
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem statistic_ceiling {u : ℝ} {j : ℕ} (hj : j < 512)
    (hu : 1/(2:ℝ)^1153 ≤ u) : -log u + j*log 2 < 1154 := by
  have hh := Real.log_le_log (by positivity) hu
  rw [one_div,Real.log_inv,Real.log_pow] at hh
  have h : (j:ℝ) ≤ 511 := by exact_mod_cast (show j ≤ 511 by omega)
  have he : 0 < log 2 := Real.log_pos (by norm_num)
  have hs := mul_le_mul_of_nonneg_right h he.le
  norm_num at hh
  linarith [Real.log_two_lt_d9]

theorem robust_reject {low loss pad y exactLow exactY : ℝ} (he : exactLow ≤ loss)
    (h : |y-exactY| + |low-exactLow| ≤ pad) (hr : y < low-pad) : exactY < loss := by
  linarith [neg_le_abs (y-exactY), le_abs_self (low-exactLow)]

theorem robust_accept {high loss pad y exactHigh exactY : ℝ} (he : loss ≤ exactHigh)
    (h : |y-exactY| + |high-exactHigh| ≤ pad) (hr : high+pad < y) : loss < exactY := by
  linarith [le_abs_self (y-exactY), neg_le_abs (high-exactHigh)]

theorem twenty_rounds :
    (1+1/(2:ℝ)^53)^20-1 < (1/10^10)/700 ∧
    1-(1-1/(2:ℝ)^53)^20 < (1/10^10)/700 := by norm_num

end RenewableSelfRevision.Report
