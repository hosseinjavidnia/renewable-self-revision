import RenewableSelfRevision.Hardware.ClockPlan

open Finset
namespace RenewableSelfRevision.Hardware.Counter

def digit (i j : ℕ) := i/2^j % 2

def flips (a n d : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range d, if digit (a+i) j = digit (a+i+1) j then 0 else 1

theorem toggle (a j : ℕ) :
    (if digit a j = digit (a+1) j then 0 else 1) + a/2^j = (a+1)/2^j := by
  unfold digit
  rw [Nat.succ_div]
  split <;> split <;> omega

theorem column (a j n : ℕ) :
    (∑ i ∈ range n, if digit (a+i) j = digit (a+i+1) j then 0 else 1) +
      a/2^j = (a+n)/2^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := toggle (a+n) j
    rw [← Nat.add_assoc a n 1]
    omega

theorem tally (a n d : ℕ) : flips a n d =
    ∑ j ∈ range d, ((a+n)/2^j-a/2^j) := by
  rw [flips,sum_comm]
  exact sum_congr rfl fun j _ => by rw [← column a j n,Nat.add_sub_cancel]

theorem fill (n d : ℕ) : flips 0 n d ≤ 2*n := by
  have hh (n d : ℕ) : ∑ j ∈ range d, n/2^j ≤ 2*n := by
    induction d generalizing n with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ']
      simp only [pow_succ', ←Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
      have h := ih (n/2)
      omega
  simpa only [tally,zero_add,Nat.zero_div,Nat.sub_zero] using hh n d

theorem sweep (a n d : ℕ) : flips a n d ≤ 2*n+d := by
  have hh := fill n d
  rw [tally] at hh ⊢
  simp only [zero_add,Nat.zero_div,Nat.sub_zero] at hh
  calc
    _ ≤ ∑ j ∈ range d, (n/2^j+1) := by
      apply sum_le_sum
      intro j _
      rw [Nat.add_div (by positivity),Nat.add_assoc,Nat.add_sub_cancel_left]
      exact Nat.add_le_add_left (by split <;> decide) _
    _ = _ + d := by rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    _ ≤ _ := Nat.add_le_add_right hh _

theorem cost (W : ℕ) : let d := W.log2+1
    W < 2^d ∧ flips 0 W d ≤ 2*W ∧ ∀ a n : ℕ, flips a n d ≤ 2*n+d :=
  ⟨Nat.lt_log2_self,fill _ _,fun _ _ => sweep ..⟩

/-- The guarded steady tick interface. Never expose a carry in progress.
Count and exposure counters have independent storage. -/
theorem timer_capacity (D J n : ℕ) :
    let m := n*J
    let d := m.log2+1
    let b := n.log2+1
    (∀ i ≤ n, ∀ j ≤ J, i*j < 2^d) ∧ (∀ i ≤ n, i < 2^b) ∧
    (∀ i ≤ n, (i:ℝ) * bucket D J ≤ bucket D m) ∧
    flips 0 n b + flips 0 m d ≤ 2*(n+m) := by
  dsimp only
  refine ⟨fun i hi j hj => lt_of_le_of_lt (Nat.mul_le_mul hi hj) Nat.lt_log2_self,
    fun i hi => lt_of_le_of_lt hi Nat.lt_log2_self,?_,?_⟩
  · intro i hi
    rw [bucket,bucket,Nat.cast_mul,← mul_div_assoc]
    gcongr
  linarith [fill n (n.log2+1),fill (n*J) ((n*J).log2+1)]

/-- Compulsory refresh is debited for every word. Receipt of power on
the bus does not authorize retention beyond the paid deadline. -/
def refreshed (charge per words : ℕ) := ∀ j ≤ words, per*j ≤ charge

theorem deadline (charge per words : ℕ) :
    refreshed charge per words ↔ per*words ≤ charge :=
  ⟨fun h => h words le_rfl,fun h _ hj => (Nat.mul_le_mul_left per hj).trans h⟩

end RenewableSelfRevision.Hardware.Counter
