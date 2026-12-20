import RenewableSelfRevision.Heat.Series
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Locally uniform bounds for the differentiated heat series. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology Set

def timeTerm (v τ x : ℝ) (j : ℕ) :=
  -v*(-1:ℝ)^j*k j * exp (-(v*(k j)^2*τ)/2) * cos (k j*x)

def spaceTerm (v τ x : ℝ) (j : ℕ) :=
  -2*(-1:ℝ)^j * exp (-(v*(k j)^2*τ)/2) * sin (k j*x)

def dt (v τ x : ℝ) := ∑' j, timeTerm v τ x j
def dx (v τ x : ℝ) := ∑' j, spaceTerm v τ x j

variable {v τ δ x : ℝ}

theorem derive_time (v τ x : ℝ) (j : ℕ) :
    HasDerivAt (fun t => term v t x j) (timeTerm v τ x j) τ := by
  have he := (((((hasDerivAt_id' τ).const_mul (v*(k j)^2)).neg.div_const 2).exp).const_mul
    (2*(-1:ℝ)^j/k j)).mul_const (cos (k j*x))
  convert he using 1
  simp only [Pi.neg_apply]
  unfold timeTerm
  have hk := k_pos j
  field_simp

theorem derive_space (v τ x : ℝ) (j : ℕ) :
    HasDerivAt (fun y => term v τ y j) (spaceTerm v τ x j) x := by
  have he := ((hasDerivAt_id' x).const_mul (k j)).cos.const_mul
    (2*(-1:ℝ)^j/k j * exp (-(v*(k j)^2*τ)/2))
  convert he using 1
  unfold spaceTerm
  have hk := k_pos j
  field_simp

theorem derive_second (hv : 0 < v) (τ x : ℝ) (j : ℕ) :
    HasDerivAt (fun y => spaceTerm v τ y j) (2/v * timeTerm v τ x j) x := by
  have he := ((hasDerivAt_id' x).const_mul (k j)).sin.const_mul
    (-2*(-1:ℝ)^j * exp (-(v*(k j)^2*τ)/2))
  convert he using 1
  unfold timeTerm
  field_simp

theorem k_lower (j : ℕ) : 1 ≤ k j ∧ (j:ℝ) ≤ k j := by
  have he : ((j:ℝ)+1/2)*2 ≤ k j := mul_le_mul_of_nonneg_left two_le_pi (by positivity)
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem exp_bound (hv : 0 < v) (hd : 0 < δ) (ht : δ ≤ τ) (j : ℕ) :
    exp (-(v*(k j)^2*τ)/2) ≤ exp (-(v*δ/4)*j) := by
  obtain ⟨hl,hh⟩ := k_lower j
  have he : (j:ℝ) ≤ k j ^ 2 := by nlinarith
  have hu := mul_le_mul he ht hd.le (sq_nonneg _)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hu hv.le,
    mul_nonneg (mul_nonneg hv.le hd.le) (Nat.cast_nonneg (α:=ℝ) j)]

theorem space_bound (hv : 0 < v) (hd : 0 < δ) (ht : δ ≤ τ) (x : ℝ) (j : ℕ) :
    ‖spaceTerm v τ x j‖ ≤ 4 * exp (-(v*δ/4)*j) := by
  rw [spaceTerm,norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg 1,abs_one,one_pow,mul_one,
    abs_neg,abs_of_pos two_pos,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    (mul_le_mul (by norm_num) (exp_bound hv hd ht j) (exp_pos _).le (by norm_num))

theorem time_bound (hv : 0 < v) (hd : 0 < δ) (ht : δ ≤ τ) (x : ℝ) (j : ℕ) :
    ‖timeTerm v τ x j‖ ≤ (1/δ) * (4 * exp (-(v*δ/4)*j)) := by
  obtain ⟨hl,hh⟩ := k_lower j
  have he : k j ≤ k j ^ 2 := by nlinarith
  have hu := mul_le_mul he ht hd.le (sq_nonneg _)
  have hc : v*k j*δ/4 ≤ v*(k j)^2*τ/4 := by
    linarith [mul_le_mul_of_nonneg_left hu hv.le]
  have ha : v*k j*δ/4 ≤ exp (v*(k j)^2*τ/4) :=
    hc.trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
  have hk := k_pos j
  rw [timeTerm,norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg 1,abs_one,one_pow,
    mul_one,abs_neg,abs_of_pos hv,abs_of_pos hk,abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
  have hb : v*k j ≤ 1/δ * (4*exp (v*(k j)^2*τ/4)) := by
    rw [one_div,le_inv_mul_iff₀ hd]
    linarith
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hv.le hd.le)]

end RenewableSelfRevision.Heat
