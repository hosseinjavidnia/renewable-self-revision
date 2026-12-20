import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
Independent outward evaluation of log by the ordinary Taylor series rather
than the atanh-based fixed point method. All sums use one exact denominator.
-/
noncomputable section
namespace RenewableSelfRevision.Certificates.LogAudit
open Finset Real

def numerator (n a b : ℕ) :=
  ∑ i ∈ range n, a^(i+1) * b^(n-(i+1)) * (n.factorial / (i+1))

def denominator (n b : ℕ) := n.factorial * b^n

def polynomial (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, x^(i+1) / ((i:ℝ)+1)

theorem denominator_pos (n : ℕ) {b : ℕ} (h : 0 < b) : 0 < denominator n b :=
  mul_pos (Nat.factorial_pos n) (pow_pos h n)

theorem exact_polynomial (n a : ℕ) {b : ℕ} (h : 0 < b) :
    (numerator n a b:ℝ) / denominator n b = polynomial n ((a:ℝ)/b) := by
  unfold numerator polynomial denominator
  rw [Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have fac : ((n.factorial / (i+1):ℕ):ℝ) * ((i:ℝ)+1) = n.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos i) hi')
  have pow : (b:ℝ)^(n-(i+1)) * b^(i+1) = b^n := by
    exact_mod_cast Nat.pow_sub_mul_pow b hi'
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hb : 0 < (b:ℝ) := by exact_mod_cast h
  simp only [Nat.cast_mul,Nat.cast_pow,div_pow]
  field_simp
  calc
    _ = (a:ℝ)^(i+1) * ((b:ℝ)^(n-(i+1)) * b^(i+1)) *
       (((n.factorial / (i+1):ℕ):ℝ) * ((i:ℝ)+1)) := by ring
    _ = _ := by rw [pow,fac]; ring

theorem truncation {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) (n : ℕ) :
    |polynomial n x + log (1-x)| ≤ 1/(2:ℝ)^n := by
  have ht := abs_log_sub_add_sum_range_le (by rw [abs_of_nonneg hx]; linarith : |x| < 1) n
  rw [abs_of_nonneg hx] at ht
  refine ht.trans ?_
  calc
    _ ≤ (1/2:ℝ)^(n+1)/(1/2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hx h (n+1)) (by norm_num) (by linarith)
    _ = _ := by rw [pow_succ,div_pow]; ring

/-- Outward-round the one exact rational sum by integers d and e in units of 1/D. -/
theorem tick {n a b D d e : ℕ} (hb : 0 < b) (ha : 2*a ≤ b) (hD : 0 < D)
    (hd : d * denominator n b ≤ D * numerator n a b)
    (he : D * numerator n a b ≤ e * denominator n b) :
    (d:ℝ)/D - 1/(2:ℝ)^n ≤ -log (1-(a:ℝ)/b) ∧
    -log (1-(a:ℝ)/b) ≤ (e:ℝ)/D + 1/(2:ℝ)^n := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have small : (a:ℝ)/b ≤ 1/2 := by
    rw [div_le_div_iff₀ hb' (by norm_num),one_mul,mul_comm]
    exact_mod_cast ha
  have dv : 0 < (D:ℝ) := by exact_mod_cast hD
  have dz : 0 < (denominator n b:ℝ) := by exact_mod_cast denominator_pos n hb
  have l : (d:ℝ)/D ≤ polynomial n ((a:ℝ)/b) := by
    rw [← exact_polynomial n a hb, div_le_div_iff₀ dv dz,mul_comm _ (D:ℝ)]
    exact_mod_cast hd
  have r : polynomial n ((a:ℝ)/b) ≤ (e:ℝ)/D := by
    rw [← exact_polynomial n a hb, div_le_div_iff₀ dz dv,mul_comm _ (D:ℝ)]
    exact_mod_cast he
  obtain ⟨hl,hr⟩ := abs_le.mp (truncation (by positivity) small n)
  constructor <;> linarith only [l,r,hl,hr]

theorem reduce {r w a b c d : ℝ} (k : ℕ) (h : r = 2^k*w) (hw : 1 ≤ w)
    (l : a ≤ -log (1-(1-1/w))) (u : -log (1-(1-1/w)) ≤ b)
    (l₂ : c ≤ -log (1-(1/2))) (u₂ : -log (1-(1/2)) ≤ d) :
    a + k*c ≤ log r ∧ log r ≤ b + k*d := by
  have e : -log (1-(1-1/w)) = log w := by rw [sub_sub_cancel,one_div,log_inv,neg_neg]
  have e₂ : -log (1-1/2) = log 2 := by
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,one_div,log_inv,neg_neg]
  rw [e] at l u
  rw [e₂] at l₂ u₂
  rw [h,log_mul (by positivity) (by linarith),log_pow,add_comm ((k:ℝ)*log 2)]
  exact ⟨add_le_add l (mul_le_mul_of_nonneg_left l₂ (by positivity)),
    add_le_add u (mul_le_mul_of_nonneg_left u₂ (by positivity))⟩

theorem reverse {r a b : ℝ} (l : a ≤ log r) (u : log r ≤ b) :
    -b ≤ log r⁻¹ ∧ log r⁻¹ ≤ -a := by
  rw [log_inv]
  exact ⟨neg_le_neg u,neg_le_neg l⟩

end RenewableSelfRevision.Certificates.LogAudit
