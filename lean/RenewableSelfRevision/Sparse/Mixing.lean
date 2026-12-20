import RenewableSelfRevision.Sparse.Growth

/-! Geometric convergence by an explicit minorization at a fixed
power.  The definition of geometric mixing itself permits transients. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  (Q : Matrix S S ℝ) (μ : S → ℝ)

def Stochastic := NN Q ∧ Q *ᵥ 1 = 1
def Primitive := ∃ m : ℕ, 0 < m ∧ ∀ i j, 0 < (Q ^ m) i j
def Mixing := ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
  ∀ n : ℕ, ∀ i j, |(Q ^ n) i j - μ j| ≤ C * q ^ n

variable {Q μ}

theorem Stochastic.power (h : Stochastic Q) (m : ℕ) : Stochastic (Q ^ m) := by
  refine ⟨pow_nn h.1 m,?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',←mulVec_mulVec,ih,h.2]

omit [DecidableEq S] in
theorem Stochastic.total (h : Stochastic Q) (i : S) : ∑ j, Q i j = 1 := by
  simpa [mulVec,dotProduct] using congrFun h.2 i

theorem stationary_power (h : μ ᵥ* Q = μ) (m : ℕ) : μ ᵥ* Q ^ m = μ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,←vecMul_vecMul,ih,h]

theorem minorize (hp : Primitive Q) (μ : S → ℝ) :
    ∃ (m : ℕ) (ε : ℝ), 0 < m ∧ 0 < ε ∧ ε < 1 ∧ ∀ i j, ε * μ j ≤ (Q ^ m) i j := by
  obtain ⟨m,hm,h⟩ := hp
  obtain ⟨C,hc,hb⟩ := finite_ratio (fun p : S × S => μ p.2)
    (fun p => h p.1 p.2)
  refine ⟨m,(C+1)⁻¹,hm,by positivity,inv_lt_one_of_one_lt₀ (by linarith),fun i j => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (hb (i,j)).trans (mul_le_mul_of_nonneg_right (by simp) (h i j).le)

theorem contract_rows (hq : Stochastic Q) (hs : μ ᵥ* Q = μ) (ht : ∑ i, μ i = 1)
    {m n : ℕ} {ε B : ℝ} (hb : ∀ i j, ε * μ j ≤ (Q ^ m) i j)
    (h : ∀ i j, |(Q ^ n) i j - μ j| ≤ B) (i j : S) :
    |(Q ^ (m+n)) i j - μ j| ≤ (1-ε)*B := by
  have he : (Q ^ (m+n)) i j - μ j =
      ∑ k, ((Q ^ m) i k - ε * μ k) * ((Q ^ n) k j - μ j) := by
    have hh : ∑ k, μ k * (Q ^ n) k j = μ j := congrFun (stationary_power hs n) j
    rw [pow_add,Matrix.mul_apply]
    simp only [sub_mul,mul_sub,sum_sub_distrib,mul_assoc ε,←mul_sum,←sum_mul,hh,ht,
      (hq.power m).total]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, ((Q ^ m) i k - ε * μ k) * B := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hb _ _))]
      exact mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr (hb _ _))
    _ = _ := by rw [←sum_mul,sum_sub_distrib,←mul_sum,ht,(hq.power m).total,mul_one]

theorem primitive_mixing (hq : Stochastic Q) (hp : Primitive Q) (hs : μ ᵥ* Q = μ)
    (ht : ∑ i, μ i = 1) : Mixing Q μ := by
  obtain ⟨m,ε,hm,he,he',hb⟩ := minorize hp μ
  let q := exp (log (1-ε) / m)
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hq' : 0 < q := exp_pos _
  have hl : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (log_neg (by linarith)
    (by linarith)) hmp)
  have hpow : q^m = 1-ε := by
    rw [show q = exp _ from rfl,←exp_nat_mul,mul_div_cancel₀ _ hmp.ne',exp_log (by linarith)]
  obtain ⟨C,hc,h⟩ := finite_ratio
    (fun p : Fin m × S × S => |(Q ^ p.1.val) p.2.1 p.2.2 - μ p.2.2|)
    (fun p => pow_pos hq' p.1.val)
  refine ⟨C,q,hc.le,hq'.le,hl,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · exact fun i j => h (⟨n,hn⟩,i,j)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    intro i j
    apply (contract_rows hq hs ht hb (ih k (by omega)) i j).trans_eq
    rw [pow_add,hpow]
    ring

theorem Mixing.limit (h : Mixing Q μ) (i j : S) : Tendsto (fun n : ℕ => (Q ^ n) i j)
    atTop (𝓝 (μ j)) := by
  obtain ⟨C,q,_,hq,hl,hb⟩ := h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).const_mul C
  rw [mul_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hb n i j) ht)

end RenewableSelfRevision.Sparse
