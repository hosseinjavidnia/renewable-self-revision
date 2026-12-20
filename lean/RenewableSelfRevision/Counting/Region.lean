import RenewableSelfRevision.Counting.Sure
import Mathlib.Data.Set.Finite.Basic

/-! Fully observed statewise selectors. The action type may be infinite.
Even an action attaining the supremum need not exist. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Control
open Finset
open scoped Classical
variable {S : Type} {A : Type*} [Fintype S] (K : S → A → S → ℝ)
  (legal : S → Set A) (D : Set S)

structure Rows : Prop where
  nn : ∀ i, ∀ a ∈ legal i, ∀ j, 0 ≤ K i a j
  cap : ∀ i, ∀ a ∈ legal i, ∑ j, K i a j ≤ 1

def inside (i : S) (a : A) (T : Set S) := ∑ j, K i a j * T.indicator (fun _ => (1:ℝ)) j

def shrink (T : Set S) := {i | i ∈ T ∧ ∃ a ∈ legal i, inside K i a T = 1}

def region : ℕ → Set S
  | 0 => D
  | n+1 => shrink K legal (region n)

def viable := region K legal D (Fintype.card S)

theorem decreasing : Antitone (region K legal D) :=
  antitone_nat_of_succ_le fun _ _ h => h.1

theorem fixed : shrink K legal (viable K legal D) = viable K legal D := by
  let f := region K legal D
  have pers (m : ℕ) (h : f (m+1) = f m) (n) (hn : m ≤ n) :
      f (n+1) = f n := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n _ ih => exact congrArg (shrink K legal) ih
  have drops (n : ℕ) (h : f (n+1) ≠ f n) :
      (f (n+1)).toFinset.card + n + 1 ≤ Fintype.card S := by
    induction n with
    | zero =>
      have lt : (f 1).toFinset ⊂ (f 0).toFinset :=
        Set.toFinset_ssubset_toFinset.mpr
          (Set.ssubset_iff_subset_ne.mpr ⟨decreasing K legal D (by decide : 0 ≤ 1),h⟩)
      simpa using (card_lt_card lt).trans_le (card_le_univ _)
    | succ n ih =>
      have prev := ih fun e => h (pers n e (n+1) (by omega))
      have lt : (f (n+1+1)).toFinset ⊂ (f (n+1)).toFinset :=
        Set.toFinset_ssubset_toFinset.mpr (Set.ssubset_iff_subset_ne.mpr
          ⟨decreasing K legal D (Nat.le_succ (n+1)),h⟩)
      have := card_lt_card lt
      omega
  by_contra hb
  have := drops (Fintype.card S) hb
  omega

theorem admissible {i : S} (hi : i ∈ viable K legal D) : i ∈ D :=
  decreasing K legal D (Nat.zero_le _) hi

variable {K legal D}
theorem contained (h : Rows K legal) {i : S} {a : A} (ha : a ∈ legal i) {T : Set S} :
    inside K i a T = 1 ↔ (∑ j, K i a j = 1 ∧ ∀ j, 0 < K i a j → j ∈ T) := by
  have hn := h.nn i a ha
  have hv : ∀ j, T.indicator (fun _ => (1:ℝ)) j ≤ 1 := by
    intro j
    simp only [Set.indicator]
    split <;> simp
  constructor
  · intro he
    have hu := le_antisymm (h.cap i a ha) (he.ge.trans (sum_le_sum
      (fun j _ => mul_le_of_le_one_right (hn j) (hv j))))
    refine ⟨hu,fun j hj => ?_⟩
    have hp := supported_eq hn hv (he.trans hu.symm) j hj
    by_contra hb
    simp [hb] at hp
  · rintro ⟨he,hp⟩
    refine Eq.trans (sum_congr rfl ?_) he
    intro j _
    rcases (hn j).eq_or_lt with hz | hj
    · simp [← hz]
    · simp [hp j hj]

end RenewableSelfRevision.Counting.Control
