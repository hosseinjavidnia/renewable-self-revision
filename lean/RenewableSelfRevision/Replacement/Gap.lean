import RenewableSelfRevision.Report.Tails

noncomputable section
namespace RenewableSelfRevision.Replacement
open Finset Real Report
open scoped Classical
variable {n m : ℕ} {p x : ℝ}

def tail (n m : ℕ) (p : ℝ) :=
  ∑ k ∈ range (n+1), if m ≤ k then mass n p k else 0
def divergence (x p : ℝ) :=
  x*log (x/p) + (1-x)*log ((1-x)/(1-p))

theorem tilt {z : ℝ} (hp : 0 < p) (hq : p < 1) (hz : 0 ≤ z) (m : ℕ) :
    tail n m p * exp (m*z) ≤ (p*exp z+(1-p))^n := by
  rw [tail,Finset.sum_mul,←weighted_mass]
  apply Finset.sum_le_sum
  intro k hk
  have hh := mass_pos hp hq (Nat.le_of_lt_succ (mem_range.mp hk))
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hz)) hh.le
  rw [zero_mul]
  positivity

theorem interior (hp : 0 < p) (hl : p < x) (hu : x < 1)
    (hx : (m:ℝ) = n*x) :
    tail n m p ≤ exp (-(n:ℝ)*divergence x p) := by
  let a := log (x/p)
  let b := log ((1-x)/(1-p))
  have hx' := hp.trans hl
  have hh := hl.trans hu
  have ha : 0 < a := log_pos ((one_lt_div hp).mpr hl)
  have he : 0 < (1-x)/(1-p) := div_pos (by linarith) (by linarith)
  have hb : b < 0 := log_neg he ((div_lt_one (by linarith)).mpr (by linarith))
  have hid : p*exp (a-b)+(1-p) = exp (-b) := by
    rw [exp_sub,exp_neg]
    unfold a b
    rw [exp_log (by positivity),exp_log he]
    have he₁ : 0 < 1-x := by linarith
    have he₂ : 0 < 1-p := by linarith
    field_simp
    ring
  have ht := tilt (n:=n) hp hh (show 0 ≤ a-b by linarith) m
  rw [hid,←exp_nat_mul,hx] at ht
  apply (mul_le_mul_iff_left₀ (exp_pos (n*x*(a-b)))).mp
  rw [←exp_add]
  convert ht using 2
  unfold divergence a b
  ring

theorem top (n : ℕ) (p : ℝ) : tail n n p = p^n := by
  rw [tail,Finset.sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [mass]
  intro k hk hkn
  rw [if_neg (by have := mem_range.mp hk;omega)]

theorem chernoff (hn : 0 < n) (hm : m ≤ n) (hp : 0 < p) (h : p < (m:ℝ)/n) :
    tail n m p ≤ exp (-(n:ℝ)*divergence (m/n) p) := by
  have hv : (0:ℝ) < n := by positivity
  rcases hm.eq_or_lt with he|hl
  · subst m
    rw [div_self hv.ne',top,divergence,one_div,log_inv,sub_self,zero_mul,add_zero,one_mul,
      neg_mul_neg,exp_nat_mul,exp_log hp]
  exact interior hp h ((div_lt_one hv).mpr (by exact_mod_cast hl))
    (mul_div_cancel₀ _ hv.ne').symm

end RenewableSelfRevision.Replacement
