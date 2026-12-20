import RenewableSelfRevision.Report.Corrections

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Stirling

theorem log_tail {z y : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/100)
    (hy : HasSum (fun k : ℕ => 1/(2*((k+1:ℕ):ℝ)+1) * (z^2)^(k+1)) y) :
    |y-logTerms z| ≤ 2*z^22 := by
  let f := fun k : ℕ => 1/(2*((k+1:ℕ):ℝ)+1) * (z^2)^(k+1)
  have he : ∑ i ∈ range 10, f i = logTerms z := by
    unfold f logTerms
    norm_num [Finset.sum_range_succ]
    ring
  have hh : HasSum (fun k : ℕ => f (k+10)) (y-logTerms z) := by
    rw [hasSum_nat_add_iff,he,sub_add_cancel]
    exact hy
  have ht : z^2 ≤ 1/2 := by nlinarith
  have h₀ : 0 ≤ y-logTerms z := by
    apply hasSum_le (f:=fun _ : ℕ => (0:ℝ)) _ hasSum_zero hh
    intro k
    unfold f
    positivity
  have h₁ := (hasSum_geometric_of_lt_one (sq_nonneg z) (show z^2<1 by linarith)).mul_left (z^22)
  rw [abs_of_nonneg h₀]
  refine le_trans (hasSum_le ?_ hh h₁) ?_
  · intro k
    unfold f
    rw [show k+10+1=k+11 by omega, pow_add, ← pow_mul z 2 11, mul_comm ((z^2)^k)]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (k+11)]))
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith))
      (pow_nonneg hz _)

def err (n : ℕ) := log (stirlingSeq n) - correction (1/(n:ℝ))

theorem step_error (n : ℕ) (hn : 100 ≤ n) :
    |err n-err (n+1)| ≤ 1000000/(n:ℝ)^22 := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  let z := 1/(2*(n:ℝ)+1)
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1/100 := by
    unfold z
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hh : |log (stirlingSeq n)-log (stirlingSeq (n+1))-logTerms z| ≤ 2*z^22 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact log_tail hz hu (log_stirlingSeq_diff_hasSum i)
  have h := correction_bound hz hu
  have hp : (0:ℝ)<n := by linarith
  have e : 2*z/(1-z)=1/(n:ℝ) := by
    unfold z
    field_simp
    ring
  have f : 2*z/(1+z)=1/((n+1:ℕ):ℝ) := by
    unfold z
    push_cast
    field_simp
    ring
  rw [e,f] at h
  have hstep : |err n-err (n+1)| ≤ 800000000002*z^22 := by
    unfold err
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hx : z ≤ 1/(2*(n:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  refine hstep.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hx 22)
    (by norm_num)).trans ?_)
  rw [div_pow,one_pow,mul_pow]
  field_simp
  norm_num


theorem reciprocal_step {x : ℝ} (hx : 2 ≤ x) :
    1000000/x^22 ≤ 1000000/x^21-1000000/(x+1)^21 := by
  have hp : 0 < x := by linarith
  have he : x/(x+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hh : (x/(x+1))^21 ≤ (x/(x+1))^2 :=
    pow_le_pow_of_le_one (by positivity) he (by decide)
  have ht : (x/(x+1))^2 ≤ 1-1/x := by
    field_simp
    nlinarith
  have h := hh.trans ht
  rw [div_pow] at h
  field_simp at h ⊢
  linarith

theorem error_cauchy (n m : ℕ) (hn : 100 ≤ n) (hm : n ≤ m) :
    |err n-err m| ≤ 1000000/(n:ℝ)^21-1000000/(m:ℝ)^21 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he := (step_error m (by omega)).trans
      (reciprocal_step (show 2 ≤ (m:ℝ) by exact_mod_cast (show 2 ≤ m by omega)))
    rw [Nat.cast_succ]
    linarith only [abs_sub_le (err n) (err m) (err (m+1)), ih, he]

theorem error_limit : Tendsto err atTop (𝓝 (log (√π))) := by
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Continuous correction := by unfold correction; fun_prop
  have hh := (tendsto_stirlingSeq_sqrt_pi.log (by positivity)).sub
    ((hc.tendsto 0).comp h)
  have hz : correction 0 = 0 := by norm_num [correction]
  rw [hz,sub_zero] at hh
  exact hh

def logFactorial (n : ℕ) : ℝ :=
  (n+1/2)*log n - n + log (2*π)/2 + correction (1/(n:ℝ))

theorem factorial_bound (n : ℕ) (hn : 100 ≤ n) :
    |log (n.factorial:ℝ) - logFactorial n| ≤ 1000000/(n:ℝ)^21 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he : log (n.factorial:ℝ) - logFactorial n = err n - log (√π) := by
    rw [err,log_stirlingSeq_formula,logFactorial,Real.log_sqrt Real.pi_pos.le,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_div hp.ne' (by positivity),Real.log_exp]
    ring
  rw [he]
  refine le_of_tendsto ((tendsto_const_nhds (x:=err n)).sub error_limit).abs ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (error_cauchy n m hn hm).trans (sub_le_self _ (by positivity))

theorem retained_bound (n : ℕ) (hn : 1000000 ≤ n) :
    |log (n.factorial:ℝ) - logFactorial n| ≤ 1/10^120 := by
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  refine (factorial_bound n (by omega)).trans ((div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) h 21)).trans ?_)
  norm_num

theorem archived_bound (n : ℕ) (hn : 100000 ≤ n) :
    |log (n.factorial:ℝ) - logFactorial n| ≤ 1/10^99 := by
  have h : (100000:ℝ) ≤ n := by exact_mod_cast hn
  refine (factorial_bound n (by omega)).trans ((div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) h 21)).trans ?_)
  norm_num

def mixed (n : ℕ) : ℝ := if n < 1000000 then log (n.factorial:ℝ) else logFactorial n

theorem mixed_bound (n : ℕ) : |log (n.factorial:ℝ) - mixed n| ≤ 1/10^120 := by
  unfold mixed
  split_ifs with h
  · norm_num
  exact retained_bound n (le_of_not_gt h)

theorem likelihood_guard (m k n : ℕ) :
    |log (m.factorial:ℝ) + log ((n-m).factorial:ℝ) -
        log (k.factorial:ℝ) - log ((n-k).factorial:ℝ)
        - (mixed m + mixed (n-m) - mixed k - mixed (n-k))| < 1/10^110 := by
  rw [abs_lt]
  have h := abs_le.mp (mixed_bound m)
  have ht := abs_le.mp (mixed_bound (n-m))
  have g := abs_le.mp (mixed_bound k)
  have gt := abs_le.mp (mixed_bound (n-k))
  constructor <;> linarith

end RenewableSelfRevision.Report
