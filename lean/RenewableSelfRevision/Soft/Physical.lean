import RenewableSelfRevision.Soft.Control
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
/-! Raw operation mass before either exponential price is removed.
The local test quantifies over all nonnegative continuation bounds by
potential reference letter. No upper test assumes a likelihood limit. -/
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real
open scoped Classical
variable {S A X V : Type*} [Fintype A] (Q : Law S A) [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Offered (S A X V : Type*) := S → X → A → S → X → V → Bool → Prop
variable (R : Offered S A X V) (b : ℝ) (u : S → ℝ) (t : V →L[ℝ] ℝ) (p : ℝ)

def pricedRule (g : V →L[ℝ] ℝ) : Rule S A X :=
  fun i x a j y h c => ∃ m, R i x a j y m c ∧ h = g m

def restore (i j : S) (m : V) (c : Bool) :=
  discount p c * exp (b - t m + u i - u j)

def physical (P : V → Prop) : ℕ → S → X → V → ℝ → Prop
  | 0,_,_,z,v => v ≤ if P z then 1 else 0
  | n+1,i,x,z,v => ∀ y : A → ℝ, (∀ a, 0 ≤ y a) →
    (∀ a j x' m c w, R i x a j x' m c → physical P n j x' (z+m) w →
      restore b u t p i j m c * w ≤ y a) →
    v ≤ ∑ a, Q.p i a * y a

def inverseCost (g : V →L[ℝ] ℝ) (β d : ℝ) (n : ℕ) (i : S) (z : V) :=
  exp (n*b + u i + d + t z + β*g z)

theorem change_price (g : V →L[ℝ] ℝ) (β d : ℝ) (n : ℕ) (i j : S) (z m : V) (c : Bool) :
    restore b u t p i j m c * inverseCost b u t g β d n j (z+m) =
      inverseCost b u t g β d (n+1) i z * (discount p c * exp (β*g m)) := by
  simp only [restore,inverseCost,map_add,Nat.cast_succ]
  rw [mul_assoc,← exp_add,mul_left_comm,← exp_add]
  congr 2
  ring

theorem reprice (P : V → Prop) (g : V →L[ℝ] ℝ) (β d : ℝ)
    (hd : ∀ i z, P z → 0 ≤ u i + d + t z + β*g z)
    {n : ℕ} {i : S} {x : X} {z : V} {v : ℝ}
    (hv : physical Q R b u t p P n i x z v) :
    valid Q (pricedRule R g) p β n i x (v/inverseCost b u t g β d n i z) := by
  induction n generalizing i x z v with
  | zero =>
    rw [physical] at hv
    rw [valid,inverseCost,div_le_iff₀ (exp_pos _),one_mul]
    refine hv.trans ?_
    split
    · next hz => exact one_le_exp_iff.mpr (by simpa using hd i z hz)
    · exact (exp_pos _).le
  | succ n ih =>
    rw [physical] at hv
    rw [valid]
    intro y hy he
    let C := inverseCost b u t g β d (n+1) i z
    have hc : 0 < C := exp_pos _
    rw [div_le_iff₀ hc,sum_mul]
    simp_rw [mul_assoc]
    apply hv (fun a => y a*C) (fun _ => mul_nonneg (hy _) hc.le)
    intro a j x' m c w ha hw
    have hh := he a j x' (g m) c _ ⟨m,ha,rfl⟩ (ih hw)
    have hj : 0 < inverseCost b u t g β d n j (z+m) := exp_pos _
    rw [← mul_div_assoc,div_le_iff₀ hj] at hh
    apply le_of_mul_le_mul_right _ hj
    rw [mul_right_comm,change_price,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by ring)

end RenewableSelfRevision.Soft
