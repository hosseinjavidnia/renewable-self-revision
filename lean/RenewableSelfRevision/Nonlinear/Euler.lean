import RenewableSelfRevision.Nonlinear.Split

/-! Discrete clipped updates on a nondecreasing grid. Repeated times
allow arbitrary ordered payments. The drift may be evaluated earlier in
the word at q j, including the first state of the word. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ}
  {b : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ}

def stepSize (t : ℕ → Time T) (j : ℕ) := (t (j+1)).val - (t j).val

structure Euler (n : ℕ) (b : (κ → ℝ) → (κ → ℝ)) (t : ℕ → Time T) (q : ℕ → ℕ)
    (z y : ℕ → κ → ℝ) : Prop where
  start : (t 0).val = 0
  mono : ∀ j < n, t j ≤ t (j+1)
  past : ∀ j < n, q j ≤ j
  origin : z 0 = 0
  initial : 0 ≤ y 0
  update : ∀ j < n,
    y (j+1) = 0 ⊔ (y j + (z (j+1)-z j) + stepSize t j • b (y (q j)))

def driftSum (b : (κ → ℝ) → (κ → ℝ)) (t : ℕ → Time T) (q : ℕ → ℕ)
    (y : ℕ → κ → ℝ) : ℕ → κ → ℝ
  | 0 => 0
  | j+1 => driftSum b t q y j + stepSize t j • b (y (q j))

def drive (b : (κ → ℝ) → (κ → ℝ)) (t : ℕ → Time T) (q : ℕ → ℕ)
    (z y : ℕ → κ → ℝ) (j : ℕ) := z j + driftSum b t q y j

namespace Euler
variable (h : Euler n b t q z y) {j i : ℕ}
include h

omit [Fintype κ] in
theorem ordered (hi : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (h.mono k (by omega))

omit [Fintype κ] in
theorem step_nn (hj : j < n) : 0 ≤ stepSize t j := sub_nonneg.mpr (h.mono j hj)

omit [Fintype κ] in
theorem nonneg (hj : j ≤ n) : 0 ≤ y j := by
  cases j with
  | zero => exact h.initial
  | succ j =>
    rw [h.update j hj]
    exact le_sup_left

omit [Fintype κ] in
theorem scalar_step (hj : j < n) (r : κ) :
    y (j+1) r = max 0 (y j r + (drive b t q z y (j+1) r - drive b t q z y j r)) := by
  rw [h.update j hj,drive,drive,driftSum]
  simp only [Pi.sup_apply,Pi.zero_apply,Pi.add_apply,Pi.sub_apply]
  congr 1
  ring

omit [Fintype κ] in
theorem le_iff (hj : j ≤ n) (r : κ) (A : ℝ) :
    y j r ≤ A ↔ y 0 r + drive b t q z y j r ≤ A ∧
      ∀ i ≤ j, drive b t q z y j r - drive b t q z y i r ≤ A := by
  induction j generalizing A with
  | zero =>
    simp only [Nat.le_zero,forall_eq,drive,h.origin,driftSum,add_zero,Pi.zero_apply,sub_self]
    exact ⟨fun hy => ⟨hy,(h.initial r).trans hy⟩,fun p => p.1⟩
  | succ j ih =>
    rw [h.scalar_step hj,max_le_iff,← le_sub_iff_add_le,ih (by omega)]
    constructor
    · rintro ⟨hz,hx,hu⟩
      refine ⟨by linarith,?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hi
      · simpa using hz
      · linarith [hu i (Nat.le_of_lt_succ hi)]
    · rintro ⟨hx,hu⟩
      refine ⟨by simpa using hu (j+1) le_rfl,by linarith,?_⟩
      intro i hi
      linarith [hu i (by omega)]

omit [Fintype κ] in
theorem cover (hj : j ≤ n) (s : Time T) (hs : s ≤ t j) :
    (∃ i < j, t i ≤ s ∧ s ≤ t (i+1)) ∨ s = t j := by
  induction j with
  | zero =>
    right
    refine le_antisymm hs ?_
    change (t 0).val ≤ s.val
    rw [h.start]
    exact s.property.1
  | succ j ih =>
    left
    rcases le_total (t j) s with h' | h'
    · exact ⟨j,by omega,h',hs⟩
    · rcases ih (by omega) h' with ⟨i,hi,hu,hv⟩|rfl
      · exact ⟨i,by omega,hu,hv⟩
      · exact ⟨j,by omega,le_rfl,hs⟩

end Euler
end RenewableSelfRevision.Nonlinear
