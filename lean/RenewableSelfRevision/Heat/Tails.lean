import RenewableSelfRevision.Heat.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Tannery

/-! Pair the low and high frequencies. Modes near the negative end of
the discrete spectrum have slow decay and cannot simply be dropped. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Finset

def pair (N n i j : ℕ) :=
  (if 2*j ≤ N then mode N n i j else 0) +
  (if 2*j < N then mode N n i (N-j) else 0)

theorem walk_tsum {N i : ℕ} (hi : i ≤ N+1) (n : ℕ) :
    walk N n i = ∑' j, pair N n i j := by
  rw [tsum_eq_sum (s:=range (N+1)) (by
    intro j hj
    rw [mem_range] at hj
    simp [pair,show ¬ 2*j ≤ N by omega,show ¬ 2*j < N by omega])]
  rw [walk_expansion hi n]
  unfold pair
  rw [sum_add_distrib,← sum_range_reflect
    (fun j => if 2*j < N then mode N n i (N-j) else 0),← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [Nat.add_sub_cancel,show N-(N-j) = j by omega]
  by_cases he : 2*j ≤ N
  · simp [he,show ¬ 2*(N-j)<N by omega]
  · simp [he,show 2*(N-j)<N by omega]

theorem coeff_bound {N j : ℕ} (hj : j ≤ N) : |coeff N j| ≤ 1 / ((j:ℝ)+1/2) := by
  have hp := angle_pos N j
  have hd := d_pos N
  have hu := mul_le_sin (show 0 ≤ angle N j/2 by positivity)
    (div_le_div_of_nonneg_right (angle_lt hj).le two_pos.le)
  have he : (j:ℝ)+1/2 = d N * (2/π*(angle N j/2)) := by
    unfold angle k
    field_simp
  have hh := he.trans_le (mul_le_mul_of_nonneg_left hu hd.le)
  have hs : 0 < d N * sin (angle N j/2) := lt_of_lt_of_le (by positivity) hh
  rw [coeff,abs_div,abs_of_pos hs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity) hh

theorem coeff_two {N j : ℕ} (hj : j ≤ N) : |coeff N j| ≤ 2 := by
  refine (coeff_bound hj).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem decay {N n j : ℕ} {τ z : ℝ} (ht : 0 < τ)
    (hn : τ/2 ≤ (n:ℝ)/(d N)^2)
    (hz : 0 ≤ z) (hz' : z ≤ π/2) (hl : angle N j ≤ z) :
    |cos z ^ n| ≤ exp (-τ*j) := by
  have hh : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hz'⟩
  have hc := cos_le_one_sub_mul_cos_sq (show |z| ≤ π by rw [abs_of_nonneg hz]; linarith [pi_pos])
  have he : cos z ≤ exp (-(2/π^2*z^2)) :=
    hc.trans (by simpa only [sub_eq_neg_add] using add_one_le_exp (-(2/π^2*z^2)))
  rw [abs_pow,abs_of_nonneg hh]
  refine (pow_le_pow_left₀ hh he n).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff]
  have h0 := angle_pos N j
  calc
    _ ≤ τ * ((j:ℝ)+1/2)^2 := by
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (j:ℝ)]) ht.le
    _ ≤ 2 * ((n:ℝ)/(d N)^2) * ((j:ℝ)+1/2)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = n * (2/π^2*(angle N j)^2) := by
      unfold angle k
      have hd := d_pos N
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hl _) (by positivity)) (by positivity)

theorem paired_decay {N n j : ℕ} {τ : ℝ} (ht : 0 < τ)
    (hn : τ/2 ≤ (n:ℝ)/(d N)^2) (hj : 2*j < N) :
    |cos (angle N (N-j)) ^ n| ≤ exp (-τ*j) := by
  have h : (2:ℝ)*j+1 ≤ N := by exact_mod_cast hj
  have he : π - angle N (N-j) = ((j:ℝ)+1)*π / d N := by
    have hd := d_pos N
    rw [angle,k,Nat.cast_sub (by omega)]
    field_simp
    unfold d
    ring
  have hh : π-angle N (N-j) ≤ π/2 := by
    rw [he,div_le_iff₀ (d_pos N),mul_comm _ π,div_mul_eq_mul_div,le_div_iff₀ two_pos,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold d; linarith) pi_pos.le
  have hl : angle N j ≤ π-angle N (N-j) := by
    rw [he,angle,k]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) pi_pos.le) (d_pos _).le
  have hd := decay ht hn ((angle_pos N j).le.trans hl) hh hl
  simpa only [cos_pi_sub,abs_pow,abs_neg] using hd

theorem mode_bound (N n i j : ℕ) :
    |mode N n i j| ≤ |coeff N j| * |cos (angle N j)^n| := by
  rw [mode,abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem pair_bound {N n : ℕ} {τ : ℝ} (ht : 0 < τ)
    (hn : τ/2 ≤ (n:ℝ)/(d N)^2) (i j : ℕ) :
    ‖pair N n i j‖ ≤ 4 * exp (-τ*j) := by
  have h (l : ℕ) (hl : l ≤ N) (he : |cos (angle N l)^n| ≤ exp (-τ*j)) :
      |mode N n i l| ≤ 2 * exp (-τ*j) :=
    (mode_bound ..).trans (mul_le_mul (coeff_two hl) he (abs_nonneg _) two_pos.le)
  rw [Real.norm_eq_abs,pair,show (4:ℝ)=2+2 by norm_num,add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · split_ifs with hj
    · have h' : (2:ℝ)*j ≤ N := by exact_mod_cast hj
      have hu : angle N j ≤ π/2 := by
        rw [angle,k,div_le_iff₀ (d_pos N),mul_comm _ π,div_mul_eq_mul_div,le_div_iff₀ two_pos,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (by unfold d; linarith) pi_pos.le
      exact h j (by omega) (decay ht hn (angle_pos N j).le hu le_rfl)
    · rw [abs_zero]; positivity
  · split_ifs with hj
    · exact h _ (by omega) (paired_decay ht hn hj)
    · rw [abs_zero]; positivity

end RenewableSelfRevision.Heat
