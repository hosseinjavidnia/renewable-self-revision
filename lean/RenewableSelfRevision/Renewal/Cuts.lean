import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
For any intervention use the attainable set of success probabilities
of its permitted policies. This set may be empty or have no maximum.
The tests here concern a specified physical task on paired preparations.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal

/-- Adjoining zero assigns value zero to an empty policy menu. -/
def capability (A : Set ℝ) : ℝ := sSup (insert 0 A)

theorem menu_bdd {A : Set ℝ} (h : ∀ a ∈ A, a ≤ 1) :
    BddAbove (insert (0 : ℝ) A) := by
  refine ⟨1, ?_⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with e | e
  · rw [e]
    exact zero_le_one
  · exact h a e

theorem capability_pos {A : Set ℝ} (h : ∀ a ∈ A, a ≤ 1) :
    0 < capability A ↔ ∃ a ∈ A, 0 < a := by
  constructor
  · intro hp
    obtain ⟨a, ha, hp'⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty 0 A) hp
    rcases Set.mem_insert_iff.mp ha with e | e
    · exact False.elim ((ne_of_gt hp') e)
    · exact ⟨a, e, hp'⟩
  · rintro ⟨a, ha, hp⟩
    exact lt_of_lt_of_le hp (le_csSup (menu_bdd h) (Set.subset_insert 0 A ha))

theorem capability_zero {A : Set ℝ} (h : ∀ a ∈ A, a ≤ 1) :
    capability A = 0 ↔ ¬ ∃ a ∈ A, 0 < a := by
  rw [← capability_pos h, not_lt]
  have h0 : 0 ≤ capability A := le_csSup (menu_bdd h) (Set.mem_insert _ _)
  exact ⟨fun e => e.le, fun p => le_antisymm p h0⟩

variable {T : Type}

/-- M is the set of tokens removed. The empty intervention is intact. -/
def disabling (scores : Finset T → Set ℝ) (M : Finset T) : Prop :=
  0 < capability (scores ∅) ∧ capability (scores M) = 0

def isCut (scores : Finset T → Set ℝ) (M : Finset T) : Prop :=
  disabling scores M ∧ ∀ N ⊂ M, ¬ disabling scores N

theorem disabling_test {scores : Finset T → Set ℝ}
    (h : ∀ M, ∀ a ∈ scores M, a ≤ 1) (M : Finset T) :
    disabling scores M ↔
      (∃ a ∈ scores ∅, 0 < a) ∧ ¬∃ a ∈ scores M, 0 < a := by
  rw [disabling, capability_pos (h ∅), capability_zero (h M)]

/-- Minimality by inclusion, without assuming that more deletions
can never improve a response. -/
theorem cut_exists {scores : Finset T → Set ℝ} {M : Finset T}
    (h : disabling scores M) : ∃ N ⊆ M, isCut scores N := by
  classical
  let c := M.powerset.filter (disabling scores)
  have hc : ∀ N, N ∈ c ↔ N ⊆ M ∧ disabling scores N := by
    intro N
    rw [show c = M.powerset.filter (disabling scores) from rfl, Finset.mem_filter,
      Finset.mem_powerset]
  have hm := (hc M).mpr ⟨Finset.Subset.refl _, h⟩
  obtain ⟨N, hn, hmin⟩ := c.exists_min_image Finset.card ⟨M, hm⟩
  obtain ⟨hsub, hdis⟩ := (hc N).mp hn
  refine ⟨N, hsub, hdis, ?_⟩
  intro P hp hpd
  have pm := Finset.Subset.trans ((Finset.ssubset_def.mp hp).1) hsub
  exact Nat.not_lt_of_ge (hmin P ((hc P).mpr ⟨pm, hpd⟩)) (Finset.card_lt_card hp)

end RenewableSelfRevision.Renewal
