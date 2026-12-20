import RenewableSelfRevision.HistoricalInformation.Sensor
namespace RenewableSelfRevision.HistoricalInformation
open Real Set Finset RenewableSelfRevision.Response.Cycles

def top (n k : ℕ) := 3^k * 2^(n-k) * (n.descFactorial k / k.factorial) *
    (if 2*k < n then 2 else if n < 2*k then 0 else 1)

def numerator (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => numerator n k + top n k

theorem as_sum (n k : ℕ) : numerator n k = ∑ j ∈ range k,top n j := by
  induction k with
  | zero => simp [numerator]
  | succ k ih => rw [numerator,ih,sum_range_succ]

theorem exact_risk (n : ℕ) : risk n (3/5) * (2*5^n) = numerator n (n+1) := by
  rw [risk,as_sum,sum_mul,Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have hh : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mass,atom,Nat.choose_eq_descFactorial_div_factorial,top,reject,Nat.cast_mul,
       Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
       show (1:ℝ)-3/5=2/5 by norm_num,div_pow,div_pow]
  nth_rw 1 [show (5:ℝ)^n = 5^k*5^(n-k) by rw [←pow_add,Nat.add_sub_of_le hh]]
  split_ifs <;>push_cast <;>field_simp
  ring

def missed : ℕ → Bool
  | 0 => true
  | n+1 => missed n && decide (5^n < 10*numerator n (n+1))

theorem all_missed {m n : ℕ} (hm : missed m) (hn : n < m) :
    5^n < 10*numerator n (n+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [missed,Bool.and_eq_true,decide_eq_true_eq] at hm
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with h | h
    · exact h.symm ▸ hm.2
    exact ih hm.1 h

set_option maxHeartbeats 800000 in
theorem counts : missed 67 = true ∧ 10*numerator 67 68 < 5^67 := by decide +kernel

theorem sixty_seven : (∀ n < 67, 1/20 < risk n (3/5)) ∧ risk 67 (3/5) < 1/20 := by
  constructor
  · intro n hn
    have hh := all_missed counts.1 hn
    have hu : (5:ℝ)^n < 10 * numerator n (n+1) := by exact_mod_cast hh
    rw [←exact_risk] at hu
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 5^n by positivity)
    linarith
  · have hu : (10:ℝ) * numerator 67 (67+1) < 5^67 := by exact_mod_cast counts.2
    rw [←exact_risk] at hu
    linarith

end RenewableSelfRevision.HistoricalInformation
