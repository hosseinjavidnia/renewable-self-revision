import RenewableSelfRevision.Supply.One

/-! Charges incurred before a failed attempt count, postservice credits
are weighted by the actual transition. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S]

def outlay (K : Matrix S S ℝ) (c : S → ℝ) : ℕ → S → ℝ
  | 0 => 0
  | n+1 => c + K *ᵥ outlay K c n

theorem charges (K : Matrix S S ℝ) (ν c : S → ℝ) (n : ℕ) :
    ν ⬝ᵥ outlay K c n = ∑ j ∈ Finset.range n, ν ⬝ᵥ ((K^j) *ᵥ c) := by
  induction n generalizing ν with
  | zero => simp [outlay]
  | succ n ih =>
    rw [outlay,dotProduct_add,dotProduct_mulVec,ih,sum_range_succ',add_comm]
    simp [pow_succ',←mulVec_mulVec,dotProduct_mulVec]

theorem queries (b u v q a : ℝ) (ν : Bool → ℝ) (n : ℕ) :
    ν ⬝ᵥ outlay (one b u v q) (fun i => if i then a*u else 0) n =
      a * ∑ j ∈ Finset.range n, (ν ᵥ* (one b u v q)^j) true * u := by
  rw [charges,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [dotProduct_mulVec]
  simp [dotProduct,mul_left_comm]

theorem gross (K : Matrix S S ℝ) (ν : S → ℝ) (q : ℝ) (n : ℕ) :
    ν ⬝ᵥ outlay K (q • (K *ᵥ 1)) n =
      q * ∑ j ∈ Finset.range n, ν ⬝ᵥ ((K^(j+1)) *ᵥ 1) := by
  rw [charges,mul_sum]
  exact sum_congr rfl (fun j _ => by rw [mulVec_smul,dotProduct_smul,pow_succ,
    ←mulVec_mulVec,smul_eq_mul])

theorem discharge {W p o a : ℝ} (hw : p ≤ W) (hp : a ≤ p) (ho : 0 ≤ o) (ha : o ≤ a) :
    0 ≤ W-p ∧ 0 ≤ p-a ∧ 0 ≤ a-o ∧ 0 ≤ a ∧ a ≤ W ∧
    W = (W-p)+(p-a)+(a-o)+o ∧ W-a = (W-p)+(p-a) := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by ring,by ring⟩

theorem cover_deficit {s B w : ℝ} (h : B-s ≤ w) : min B (s+w) = B :=
  min_eq_left (by linarith)

theorem capture {p t : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ 1-Real.exp (-r*t) = p := by
  have hh : 0 < 1-p := sub_pos.mpr hp.2
  refine ⟨-Real.log (1-p)/t,div_pos (neg_pos.mpr
    (Real.log_neg hh (sub_lt_self _ hp.1))) ht,?_⟩
  rw [neg_mul,div_mul_cancel₀ _ ht.ne',neg_neg,Real.exp_log hh]; ring

end RenewableSelfRevision.Supply
