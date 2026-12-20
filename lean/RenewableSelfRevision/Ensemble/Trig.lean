import RenewableSelfRevision.Ensemble.Stationary
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RenewableSelfRevision.Ensemble.Stationary
open Multiplier Robin Filter Real Set Topology

def C (x : ℝ) := 1 - x^2/2 + x^4/24 - x^6/720
def S (x : ℝ) := x - x^3/6 + x^5/120 - x^7/5040

set_option maxHeartbeats 600000 in
theorem trig {x : ℝ} (hx : x ∈ Icc (0:ℝ) 0.1) :
    |cos x - C x| ≤ 1/10^12 ∧ |sin x - S x| ≤ 1/10^12 := by
  let z : ℂ := ↑x*Complex.I
  have hn : ‖z‖ = x := by simp [z,abs_of_nonneg hx.1]
  have he := Complex.exp_bound (x:=z) (by rw [hn]; linarith [hx.2]) (n:=8) (by norm_num)
  have hp : (∑ m ∈ Finset.range 8, z^m / m.factorial) = (C x:ℂ) + (S x:ℂ)*Complex.I := by
    unfold z C S
    push_cast
    norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq,Complex.I_pow_three,
      Complex.I_pow_four,show Complex.I^5 = Complex.I by rw [pow_succ,Complex.I_pow_four,one_mul],
      show Complex.I^6 = -1 by rw [show 6=4+2 by norm_num,pow_add,Complex.I_pow_four,Complex.I_sq,one_mul],
      show Complex.I^7 = -Complex.I by rw [show 7=4+3 by norm_num,pow_add,
        Complex.I_pow_four,Complex.I_pow_three,one_mul]]
    ring
  rw [hp,hn] at he
  have hh : ‖Complex.exp z - ((C x:ℂ) + (S x:ℂ)*Complex.I)‖ ≤ 1/(10:ℝ)^12 :=
    he.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 8)
      (by positivity)).trans (by norm_num [Nat.factorial]))
  have h1 := (Complex.abs_re_le_norm _).trans hh
  have h2 := (Complex.abs_im_le_norm _).trans hh
  simpa [z,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] using And.intro h1 h2

theorem point {x l h p q : ℝ} (hx : x ∈ Ioo (0:ℝ) 0.1)
    (hl : 0 < l) (hk : π/2+x ∈ Icc l h)
    (hs : 0 < S x - 1/10^12) (hc : 0 < C x - 1/10^12)
    (hp : p ≤ l*(S x-1/10^12)/(C x+1/10^12))
    (hq : h*(S x+1/10^12)/(C x-1/10^12) ≤ q) :
    beta (π/2+x) ∈ Icc p q := by
  obtain ⟨he,hf⟩ := trig (Ioo_subset_Icc_self hx)
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  rw [beta,sin_add,cos_add,sin_pi_div_two,cos_pi_div_two,one_mul,one_mul,zero_mul,zero_mul,add_zero,zero_sub,neg_mul_neg]
  have hh : 0 < sin x := by linarith
  have hh' := hl.trans_le (hk.1.trans hk.2)
  have hh'' : 0 < S x + 1/10^12 := by linarith
  constructor
  · refine hp.trans (div_le_div₀ (mul_nonneg (hl.trans_le hk.1).le hh.le) ?_ (by linarith) (by linarith))
    exact mul_le_mul hk.1 (by linarith) hs.le (hl.trans_le hk.1).le
  refine le_trans (div_le_div₀ (by positivity) ?_ hc (by linarith)) hq
  exact mul_le_mul hk.2 (by linarith) hh.le hh'.le

end RenewableSelfRevision.Ensemble.Stationary
