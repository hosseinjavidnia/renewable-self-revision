import RenewableSelfRevision.Soft.Detour
import Mathlib.Analysis.SpecialFunctions.Exp
/-! An upper envelope on continuation values. At each letter the entire
conditional branch can continue as a reference step, change with a fixed
penalty or lose mass. The same test applies to submixtures and to suprema. -/
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real
variable {S A X : Type*} [Fintype A] (Q : Law S A)

/-- A score in raw local units. The last bit designates a changed row. -/
abbrev Rule (S A X : Type*) := S → X → A → S → X → ℝ → Bool → Prop
variable (R : Rule S A X)

def discount (p : ℝ) (c : Bool) : ℝ := if c then p else 1

/-- An upper certificate can use a separate value for each complete
potential reference letter. Conditional mixtures only need to respect
the branch bounds. The state X may retain the entire realised history. -/
def valid (p β : ℝ) : ℕ → S → X → ℝ → Prop
  | 0,_,_,v => v ≤ 1
  | n+1,i,x,v => ∀ y : A → ℝ, (∀ a, 0 ≤ y a) →
    (∀ a j z r c w, R i x a j z r c → valid p β n j z w →
      discount p c * exp (β*r) * w ≤ y a) →
    v ≤ ∑ a, Q.p i a * y a

/-- The order on the normalized value covers arbitrary causal mixing. -/
theorem valid_mono {p β : ℝ} {n : ℕ} {i : S} {x : X} {v u : ℝ}
    (hv : valid Q R p β n i x v) (hu : u ≤ v) : valid Q R p β n i x u := by
  cases n with
  | zero => rw [valid] at *; exact hu.trans hv
  | succ n => rw [valid] at *; exact fun _ a b => hu.trans (hv _ a b)

theorem valid_mix {p β : ℝ} {n : ℕ} {i : S} {x : X} {I : Type*}
    (s : Finset I) (q v : I → ℝ) (hq : ∀ a ∈ s, 0 ≤ q a)
    (ht : ∑ a ∈ s, q a ≤ 1)
    (hv : ∀ a ∈ s, valid Q R p β n i x (v a)) :
    valid Q R p β n i x (∑ a ∈ s, q a*v a) := by
  have cmp (b : ℝ) (hb : 0 ≤ b) (h : ∀ a ∈ s, v a ≤ b) : ∑ a ∈ s, q a*v a ≤ b :=
    (sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hq a ha))).trans (by
      rw [← sum_mul]; exact mul_le_of_le_one_left hb ht)
  cases n with
  | zero =>
    simp only [valid] at *
    exact cmp 1 zero_le_one hv
  | succ n =>
    simp only [valid] at *
    intro y hy he
    exact cmp _ (sum_nonneg (fun _ _ => mul_nonneg (Q.nn _ _) (hy _))) (fun a ha => hv a ha y hy he)

/-- An unchanged step follows the reference destination. A change permits
a bounded comparison path to its specified destination. -/
def bridge (M : ℕ) (i j : S) (a : A) (c : Bool) (d : List A) : Prop :=
  Q.last (Q.dest i a) d = j ∧ d.length ≤ M ∧ (c = false → d = [])

/-- The comparison path includes all potential letters and the detours.
Each such word is an analytic witness, never a modified physical history. -/
inductive Extension (M : ℕ) : ℕ → S → X → List A → ℝ → ℕ → Prop where
| nil (i x) : Extension M 0 i x [] 0 0
| cons {n i x a j z r c d w t k} :
    R i x a j z r c → bridge Q M i j a c d → Extension M n j z w t k →
    Extension M (n+1) i x (a::(d++w)) (r+t) (c.toNat+k)

end RenewableSelfRevision.Soft
