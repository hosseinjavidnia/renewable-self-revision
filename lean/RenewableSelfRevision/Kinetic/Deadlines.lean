import RenewableSelfRevision.Kinetic.Splice

/-! A common finite list of times, with identities inserted on a side
without a jump. Simultaneous ordered operations are allowed. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

structure Pair (S : Type*) [Fintype S] where
  kernel : Bool → Mat S
  law : ∀ i, Stochastic (kernel i)

inductive Jumps (S : Type*) [Fintype S] : ℝ → ℝ → Type _
  | empty {a b} : a ≤ b → Jumps S a b
  | add {a t b} : a ≤ t → Pair S → Jumps S t b → Jumps S a b

variable {S : Type*} [Fintype S] {a b c d t : ℝ} {Q R : ℝ → Mat S}

namespace Jumps

def apply (h : Bounded Q c) (i : Bool) : {a b : ℝ} → Jumps S a b → Mat S
  | _,_, .empty h₁ => run h₁ h
  | _,_, .add h₁ k r => run h₁ h * (k.kernel i * apply h i r)

def debt : {a b : ℝ} → Jumps S a b → ℝ
  | _,_, .empty _ => 0
  | _,_, .add _ k r => ‖k.kernel true - k.kernel false‖ + debt r

variable (h : Bounded Q c) (k : Bounded R d) (i : Bool) (p : Jumps S a b)

include p in
theorem ordered : a ≤ b := by
  induction p with
  | empty he => exact he
  | add he _ _ ih => exact he.trans ih

theorem markov : Stochastic (apply h i p) := by
  induction p with
  | empty he => exact stochastic he h
  | add he k _ ih =>
    rw [apply]
    exact (stochastic he h).mul ((k.law i).mul ih)

theorem insert (ht : t ∈ Icc a b) (p : Jumps S b d) :
    apply h i (.add ht.1 ⟨fun _ => 1,fun _ => Stochastic.id⟩
      (.add ht.2 ⟨fun _ => 1,fun _ => Stochastic.id⟩ p)) =
      apply h i (.add (ht.1.trans ht.2) ⟨fun _ => 1,fun _ => Stochastic.id⟩ p) := by
  simp only [apply,one_mul,←mul_assoc]
  rw [←split (ht.1.trans ht.2) h ht]

theorem comparison : ‖apply h true p - apply k false p‖ ≤
    (∫ x in a..b, ‖Q x - R x‖) + p.debt := by
  induction p with
  | empty he => simpa [apply,debt] using perturb he h k
  | @add a t b he m r ih =>
    have hi (x y) := ((h.integrable x y).sub (k.integrable x y)).norm
    rw [apply,apply,debt,←integral_add_adjacent_intervals (hi a t) (hi t b)]
    refine (product_cost (stochastic he h) ((m.law false).mul (r.markov k false))).trans ?_
    have hj := product_cost (B:=apply h true r) (C:=m.kernel false)
      (m.law true) (r.markov k false)
    linarith [perturb he h k]

end Jumps
end RenewableSelfRevision.Kinetic
