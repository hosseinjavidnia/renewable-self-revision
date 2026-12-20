import RenewableSelfRevision.Missed.Gap

/-! Transfer a bound on reference block survival to a bound at every
horizon. The exponent loses a constant factor independent of capacity. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft
open scoped Classical
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)
  {p q β C c r u : ℝ} {n N : ℕ} {i : S} {x : X}

variable {Q R} {F : S → X → List A → Prop}

theorem iterate (ht : Test Q R p β q F) (hN : 0 < N) (hc : 0 ≤ c)
    (h : dominates Q R p β N (exp (-c))) (n : ℕ) :
    dominates Q R p β n (exp c * exp (-(c/N)*n)) := by
  have hh := (h.blocks (exp_pos _) (n/N)).combine (one ht (n%N)) one_pos
  rw [Nat.div_add_mod,mul_one,← exp_nat_mul] at hh
  intro i x v hv
  refine (hh _ _ _ hv).trans ?_
  rw [← exp_add,exp_le_exp]
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hx : (n:ℝ) ≤ N*((n/N:ℕ):ℝ) + N := by
    exact_mod_cast (show n ≤ N*(n/N)+N by
      have := Nat.mod_lt n hN
      have := Nat.div_add_mod n N
      omega)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hx hc]

theorem from_block (ht : Test Q R p β q F) (hq : 0 ≤ q) (hq' : q ≤ 1) (hN : 0 < N)
    (hc : 0 ≤ c) (h : ∀ i x, Q.probability N i (F i x) ≤ 1-c) (n : ℕ) :
    dominates Q R p β n (exp ((1-q)*c) * exp (-((1-q)*c/N)*n)) := by
  have hd := sub_nonneg.mpr hq'
  apply iterate ht hN (mul_nonneg hd hc) _ n
  intro i x v hv
  refine (gap ht hq hq' hv).trans ?_
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (h i x) hd])
    (Real.add_one_le_exp (-((1-q)*c)))

theorem half {C r : ℝ} (hC : 1 ≤ C) (hr : 0 < r) :
    let N := ⌈(2*C)/r⌉₊
    0 < N ∧ C * exp (-r*N) ≤ 1-1/2 ∧ r*N ≤ 2*C+r := by
  let N := ⌈(2*C)/r⌉₊
  have hC' : 0 < C := one_pos.trans_le hC
  have h1 : 2*C ≤ r*N := (div_le_iff₀' hr).mp (Nat.le_ceil _)
  have h2 : (N:ℝ) < 2*C/r+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (r*(N:ℝ))]
  · have := mul_lt_mul_of_pos_left h2 hr
    rw [mul_add,mul_div_cancel₀ _ hr.ne',mul_one] at this
    exact this.le

def rent (q C : ℝ) := (1-q)/2/(2*C+1)

theorem rent_pos (hq : q < 1) (hC : 1 ≤ C) : 0 < rent q C :=
  div_pos (half_pos (sub_pos.mpr hq)) (by linarith)

theorem transfer (ht : Test Q R p β q F) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hC : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ n : ℕ, ∀ i x, Q.probability n i (F i x) ≤ C*exp (-r*n)) (n : ℕ) :
    dominates Q R p β n (exp 1 * exp (-(rent q C*r)*n)) := by
  let N := ⌈2*C/r⌉₊
  obtain ⟨hN,h1,h2⟩ := half hC hr
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 ≤ (1-q)/2 := by linarith
  have hv : rent q C*r ≤ (1-q)*(1/2)/N := by
    rw [rent,div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) hn]
    nlinarith only [mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left hr' _)) hq0]
  have hh := from_block ht hq hq' hN (by norm_num : (0:ℝ) ≤ 1/2)
    (fun i x => (h N i x).trans h1) n
  intro i x v hw
  refine (hh _ _ _ hw).trans (mul_le_mul (exp_le_exp.mpr (by linarith))
    (exp_le_exp.mpr ?_) (exp_pos _).le (exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hv) (Nat.cast_nonneg _)

end RenewableSelfRevision.Missed
