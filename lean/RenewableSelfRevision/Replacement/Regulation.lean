import RenewableSelfRevision.Replacement.Neutral
import RenewableSelfRevision.Report.Slopes

noncomputable section
namespace RenewableSelfRevision.Replacement
open Report Real
variable {N : ℕ} {r s P w T : ℝ}

theorem isolated (h : 0 < N) (r p : ℝ) :
    N*r*p*chance N 1 = r*p := by
  rw [chance_eq h _ h]
  push_cast
  field_simp

theorem drift (h : 0 < N) (j : ℕ) (r s : ℝ) :
    (rate N (r*(1+s)) j - rate N r j)/N =
      r*s*(j/N:ℝ)*(1-(j/N:ℝ)) := by
  unfold rate
  field_simp
  ring

def bias (N : ℕ) (r s : ℝ) := 2*log ((N:ℝ)-1)/(r*s)

theorem takeover (hn : 2 ≤ N) (hr : 0 < r) (hs : 0 < s) :
    let x := logistic (-log ((N:ℝ)-1)) (r*s)
    (∀ t, HasDerivAt x (r*s*x t*(1-x t)) t) ∧
    x 0 = 1/(N:ℝ) ∧ StrictMono x ∧ 0 ≤ bias N r s ∧
    x (bias N r s) = 1-1/(N:ℝ) := by
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ)-1 := by linarith
  have hz : (N:ℝ) ≠ 0 := by linarith
  refine ⟨logistic_d _ _,?_,?_,?_,?_⟩
  · simp [logistic,exp_log hp]
  · intro x y h
    apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    exact add_lt_add_left (exp_lt_exp.mpr (neg_lt_neg (add_lt_add_left
      (mul_lt_mul_of_pos_left h (mul_pos hr hs)) _))) _
  · exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (by positivity)
  have he : -log ((N:ℝ)-1) + r*s*bias N r s = log ((N:ℝ)-1) := by
    rw [bias,mul_div_cancel₀ _ (mul_pos hr hs).ne']
    ring
  rw [logistic,he,exp_neg,exp_log hp]
  have hu : 1 + ((N:ℝ)-1)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- Count actual unit changes in either direction. A fixed operating
power bounds total work here, with no free initial reserve. -/
theorem power_bound {up down : ℕ} (h : 1+up = N-1+down) (hn : 2 ≤ N)
    (hw : 0 ≤ w) (hp : 0 < P) (hb : w*up ≤ P*T) :
    w*((N:ℝ)-2)/P ≤ T := by
  have hh : (N:ℝ) ≤ up+2 := by exact_mod_cast (show N ≤ up+2 by omega)
  rw [div_le_iff₀ hp,mul_comm T]
  exact (mul_le_mul_of_nonneg_left (by linarith : (N:ℝ)-2 ≤ up) hw).trans hb

end RenewableSelfRevision.Replacement
