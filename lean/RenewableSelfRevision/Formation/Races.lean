import RenewableSelfRevision.Learning.Witness
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Set RenewableSelfRevision.Learning
noncomputable section
namespace RenewableSelfRevision.Formation

theorem exp8 : exp (-8) < 0.00034 := by
  have hh := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (8:ℕ) ≠ 0)
  rw [← exp_nat_mul] at hh
  norm_num at hh
  rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (exp_pos _)]
  linarith

def race (j : ℝ) := repair j 1 2

theorem race_bounds {j : ℝ} (hj : 3 ≤ j) :
    j/(j+1) * (1-0.00034) < race j ∧ race j < j/(j+1) := by
  rw [race, repair_eq _ _ _ (by linarith)]
  have hp : 0 < j/(j+1) := div_pos (by linarith) (by linarith)
  have he := (exp_le_exp.mpr (by linarith : -((j+1)*2) ≤ (-8:ℝ))).trans_lt exp8
  constructor
  · exact mul_lt_mul_of_pos_left (by linarith) hp
  · simpa only [mul_one] using mul_lt_mul_of_pos_left
      (sub_lt_self (1:ℝ) (exp_pos (-((j+1)*2)))) hp

theorem paired :
    0.815 < race 50 * race 5 ∧ race 50 * race 5 < 0.819 ∧
    race 50 * race 3 < 0.737 ∧ 0.083 < race 5 - race 3 ∧ 0.98 < race 50 := by
  obtain ⟨hl,hu⟩ := race_bounds (j := 50) (by norm_num)
  obtain ⟨hl',hu'⟩ := race_bounds (j := 5) (by norm_num)
  obtain ⟨hl'',hu''⟩ := race_bounds (j := 3) (by norm_num)
  refine ⟨?_,?_,?_,by linarith,by linarith⟩
  · exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul hl.le hl'.le (by norm_num) (by linarith))
  · exact lt_of_le_of_lt (mul_le_mul hu.le hu'.le (by linarith) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (mul_le_mul hu.le hu''.le (by linarith) (by norm_num)) (by norm_num)

theorem polarity {C H L : ℝ} (hc : 0.999 < C) (hh : 0.999 < H) (hl : L < 0.00045) :
    0.080 < C*(race 5 - race 3) ∧ 0.040 < C * race 50 * (H-L) * (race 5 - race 3) / 2 := by
  have h := paired.2.2.2
  have h1 := mul_le_mul hc.le h.2.le (by norm_num) (by linarith)
  have h2 := mul_le_mul h1 (show 0.99855 ≤ H-L by linarith) (by norm_num) (by linarith)
  constructor
  · linarith [mul_le_mul hc.le h.1.le (by norm_num) (by linarith)]
  · linarith [mul_le_mul h2 h.1.le (by norm_num) (by linarith)]

/-- Rule for an actual pair. Any allowed prefix expenditure comes from
the high store. Each payment must be possible in chronological order. -/
def pays (r k high low : ℕ) (move : Bool) :=
  if move then k+2*r+r ≤ high ∧ r ≤ low+r
  else k+r ≤ high ∧ r ≤ low

theorem exchange (K C : ℕ) (hc : C ≤ K) :
    let B := 2*K+2
    let r := B+1
    let W := 4*r+B
    (3*r+B)+0 = (2*r+B)+r ∧
    (∀ m : Bool, pays r C (3*r+B) 0 m ↔ m = true) ∧
    (∀ m : Bool, pays r C (2*r+B) r m ↔ m = false) ∧
    3*r+B-C-2*r-r + (0+r-r) = B-C ∧
    2*r+B-C-r+(r-r) = r+B-C ∧
    (3*r+B)+r = W ∧ (∀ m : Bool, pays r C (3*r+B) r m) ∧
    (0.1 : ℝ) < ((B-C:ℕ)+1 : ℝ)/(W+2) := by
  dsimp only
  refine ⟨by omega,?_,?_,by omega,by omega,by omega,?_,?_⟩
  · intro m
    cases m <;> simp [pays] ; omega
  · intro m
    cases m <;> simp [pays] <;> omega
  · intro m
    cases m <;> simp [pays] <;> omega
  · rw [lt_div_iff₀ (by positivity)]
    have hi : C ≤ 2*K+2 := by omega
    rw [Nat.cast_sub hi]
    push_cast
    linarith [show (C:ℝ) ≤ K by exact_mod_cast hc]

def routing (y : ℝ) := 1/(1+exp (-y * log 19))

theorem lottery : routing 1 = 0.95 ∧ routing (-1) = 0.05 := by
  norm_num [routing, exp_neg, exp_log (by norm_num : (0:ℝ)<19)]

end RenewableSelfRevision.Formation
