import RenewableSelfRevision.Supply.Posterior
import RenewableSelfRevision.Supply.Flags

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Filter Topology
open scoped Classical

def successes : List Bool → ℕ
  | [] => 0
  | i::w => i.toNat + successes w

def exposure (q : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (1-q)*exposure q n (fun w => f (false::w)) +
    q*exposure q n (fun w => f (true::w))

theorem site_mean (q C : ℝ) (n : ℕ) :
    exposure q n (fun w => successes w + C) = n*q+C := by
  induction n generalizing C with
  | zero => simp [exposure,successes]
  | succ n ih =>
    rw [exposure]
    simp only [successes,Bool.toNat_false,Bool.toNat_true,Nat.cast_add,
      Nat.cast_one,zero_add]
    simp_rw [show ∀ x : ℝ, 1+x+C = x+(1+C) from fun _ => by ring,ih]
    ring

theorem site_threshold {E : Type*} [Fintype E] (q : ℝ) (A : E → ℕ)
    (C u : E → ℝ) :
    0 ≤ ∑ e, u e * exposure q (A e) (fun w => successes w + -C e) ↔
      ∑ e, u e * C e ≤ q*∑ e, u e * A e := by
  simp_rw [site_mean,←sub_eq_add_neg,mul_sub,sum_sub_distrib,mul_sum,sub_nonneg]
  rw [show ∑ e, u e * ((A e:ℝ)*q) = ∑ e, q*(u e*A e) from sum_congr rfl fun _ _ => by ring]

def restrictedProducer (b u v : ℝ) : Matrix Bool Bool ℝ :=
  diagonal (fun i => if i then ideal b u v else b)

theorem origin (b u v : ℝ) (n : ℕ) :
    let K := restrictedProducer b u v
    ((K^n) *ᵥ 1) false = b^n ∧ ((K^n) *ᵥ 1) true = ideal b u v ^ n := by
  simp [restrictedProducer,Matrix.diagonal_pow,mulVec,dotProduct,Matrix.diagonal_apply]

theorem leakage {R δ : ℝ} (hr : 0 ≤ R) (hd : 0 < δ) (M : ℕ) (hm : 1 ≤ M) :
    R * Real.exp (-δ*(M:ℝ)) ≤ R * Real.exp (-δ) := by
  apply mul_le_mul_of_nonneg_left _ hr
  rw [Real.exp_le_exp]
  nlinarith [show (1:ℝ) ≤ M by exact_mod_cast hm]

end RenewableSelfRevision.Supply
