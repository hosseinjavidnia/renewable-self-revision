import RenewableSelfRevision.Report.Binomial
import RenewableSelfRevision.Report.Threshold
import RenewableSelfRevision.Response.Confidence

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Response Predictor MeasureTheory

theorem weighted_mass {p : ℝ} (n : ℕ) (z : ℝ) :
    (∑ k ∈ range (n+1), mass n p k * exp (k*z)) = (p*exp z+(1-p))^n := by
  rw [add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [mass,Real.exp_nat_mul,mul_pow]
  ring

theorem chernoff {n : ℕ} {p z : ℝ} (hp : 0 < p) (hq : p < 1)
    (hz : 0 ≤ z) (m : ℕ) :
    (∑ k ∈ range (n+1), if m ≤ k then mass n p k else 0)
      ≤ exp (n*p*(exp z-1)-m*z) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  have hi (k : ℕ) (hk : k ∈ range (n+1)) :
      (if m ≤ k then mass n p k else 0)*exp (m*z) ≤ mass n p k*exp (k*z) := by
    have hh := mass_pos hp hq (Nat.le_of_lt_succ (mem_range.mp hk))
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hz)) hh.le
    rw [zero_mul]
    positivity
  refine (sum_le_sum hi).trans ?_
  rw [weighted_mass,mul_assoc,Real.exp_nat_mul]
  have hu : 0 < 1-p := by linarith
  apply pow_le_pow_left₀ (by positivity)
  linarith [Real.add_one_le_exp (p*(exp z-1))]

theorem thirty_one {p : ℝ} (hp : 0 < p) (h : p ≤ 0.00045) :
    (∑ k ∈ range (8192+1), if 31 ≤ k then mass 8192 p k else 0) < 16/10^18 := by
  have he : exp 2.13 ≤ 8.416 := by
    have hu := Real.exp_bound' (x:=0.13) (by norm_num) (by norm_num)
      (n:=6) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hu
    rw [show (2.13:ℝ)=1+1+13/100 by norm_num,Real.exp_add,Real.exp_add]
    refine le_trans (mul_le_mul (mul_le_mul Real.exp_one_lt_d9.le Real.exp_one_lt_d9.le
      (exp_pos _).le (by norm_num)) hu (exp_pos _).le (by norm_num)) ?_
    norm_num
  refine lt_of_le_of_lt (chernoff hp (by linarith : p < 1) (by norm_num : (0:ℝ) ≤ 2.13) 31) ?_
  rw [← Real.lt_log_iff_exp_lt (by positivity),Real.log_div (by positivity) (by positivity),
    show (16:ℝ)=2^4 by norm_num,Real.log_pow,Real.log_pow]
  norm_num
  have hh := mul_le_mul (show 8192*p ≤ 8192*0.00045 by linarith)
    (show exp 2.13 - 1 ≤ 8.416 - 1 by linarith)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))) (by norm_num)
  linarith [Real.log_two_gt_d9,log10_upper]

theorem growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Count μ 10000) : μ.real {ω | X.n ω < 13} < exp (-9000) := by
  rw [X.lower,cdf]
  have hi (i : ℕ) (h : i ∈ range 13) :
      poisson 10000 i ≤ exp (-10000)*10000^12 := by
    have hp : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
    exact mul_le_mul_of_nonneg_left ((div_le_self (by positivity) hp).trans
      (pow_le_pow_right₀ (by norm_num) (by simp at h;omega))) (exp_pos _).le
  refine lt_of_le_of_lt (sum_le_sum hi) ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_exp,Real.log_pow,show (10000:ℝ)=10^4 by norm_num,Real.log_pow]
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<13 by norm_num)
  norm_num
  linarith [log10_upper]



theorem either_tail {n : ℕ} {p q : ℝ} (hn : 0 < n) (hp : 0 < p) (hq : p < 1)
    (ht : 0 < q) :
    (∑ k ∈ range (n+1), if (q ≤ k ∧ n*p ≤ q) ∨ (k ≤ q ∧ q ≤ n*p) then
      mass n p k else 0) ≤ exp (q-n*p-q*log (q/(n*p))) := by
  let z := log (q/(n*p))
  have hz : exp z = q/(n*p) := Real.exp_log (by positivity)
  have he : q-n*p = n*p*(exp z-1) := by rw [hz];field_simp
  rw [he,exp_sub, le_div_iff₀ (exp_pos _),sum_mul]
  have hi (k : ℕ) (hk : k ∈ range (n+1)) :
      (if (q ≤ k ∧ n*p ≤ q) ∨ (k ≤ q ∧ q ≤ n*p) then mass n p k else 0)*exp (q*z)
        ≤ mass n p k*exp (k*z) := by
    have hh := mass_pos hp hq (Nat.le_of_lt_succ (mem_range.mp hk))
    split_ifs with h
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hh.le
      rcases h with ⟨hl,hu⟩|⟨hl,hu⟩
      · exact mul_le_mul_of_nonneg_right hl (Real.log_nonneg ((one_le_div (by positivity)).mpr hu))
      exact mul_le_mul_of_nonpos_right hl (Real.log_nonpos (by positivity)
        ((div_le_one (by positivity)).mpr hu))
    rw [zero_mul]
    positivity
  refine (sum_le_sum hi).trans ?_
  rw [weighted_mass,mul_assoc,Real.exp_nat_mul]
  have hu : 0 < 1-p := by linarith
  apply pow_le_pow_left₀ (by positivity)
  linarith [Real.add_one_le_exp (p*(exp z-1))]

end RenewableSelfRevision.Report

