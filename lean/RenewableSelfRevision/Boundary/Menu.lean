import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! A finite decision menu is never empty. A stopped branch still
has one continuation, namely the frozen dummy action. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open Finset
open scoped Classical

structure Menu (A : Type*) where
  allowed : Finset A
  exists_action : allowed.Nonempty

namespace Menu
variable {A : Type*} (D : Menu A) {f g : A → ℝ} {a : A} {b : ℝ}

def best (f : A → ℝ) := D.allowed.sup' D.exists_action f

theorem attained (f : A → ℝ) : ∃ a ∈ D.allowed, D.best f = f a :=
  exists_mem_eq_sup' D.exists_action _

theorem upper (h : ∀ a ∈ D.allowed, f a ≤ b) : D.best f ≤ b := sup'_le _ _ h

theorem available (f : A → ℝ) (ha : a ∈ D.allowed) : f a ≤ D.best f := le_sup' f ha

theorem monotone (h : ∀ a ∈ D.allowed, f a ≤ g a) : D.best f ≤ D.best g :=
  D.upper fun a ha => (h a ha).trans (D.available g ha)

theorem lottery (f : A → ℝ) {p : A → ℝ} (hn : ∀ a ∈ D.allowed, 0 ≤ p a)
    (ht : ∑ a ∈ D.allowed, p a = 1) :
    (∑ a ∈ D.allowed, p a * f a) ≤ D.best f := by
  refine (sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (D.available f ha) (hn _ ha))).trans ?_
  rw [←sum_mul,ht,one_mul]

theorem reaches (f : A → ℝ) (b : ℝ) : b ≤ D.best f ↔ ∃ a ∈ D.allowed, b ≤ f a := by
  constructor
  · intro hb
    obtain ⟨a,ha,he⟩ := D.attained f
    exact ⟨a,ha,hb.trans_eq he⟩
  rintro ⟨a,ha,hb⟩
  exact hb.trans (D.available f ha)

theorem required (small : Menu A) (f : A → ℝ) (b : ℝ) :
    small.best f < b ∧ b ≤ D.best f ↔
      (∀ a ∈ small.allowed, f a < b) ∧ (∃ a ∈ D.allowed, b ≤ f a) := by
  rw [D.reaches]
  constructor
  · rintro ⟨hu,he⟩
    exact ⟨fun a ha => (small.available f ha).trans_lt hu,he⟩
  rintro ⟨hu,he⟩
  obtain ⟨a,ha,h⟩ := small.attained f
  exact ⟨h.trans_lt (hu a ha),he⟩

end Menu
end RenewableSelfRevision.Boundary
