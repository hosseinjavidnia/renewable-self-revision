import RenewableSelfRevision.Nonlinear.Aligned
import RenewableSelfRevision.Nonlinear.Order

/-! Terminals are passed into the next word. Every operation can have
additional internal payment tests. No continuity of the payment data
as a function of the mode is needed for concatenation. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

structure Book (S A κ : Type*) where
  out : ℝ → S → A → (κ → ℝ) → (κ → ℝ)
  cuts : ℝ → S → A → (κ → ℝ) → Set (κ → ℝ)
  nn : ∀ B i a x, 0 ≤ x → 0 ≤ out B i a x
  internal : ∀ B i a x, 0 ≤ x → ∀ y ∈ cuts B i a x, 0 ≤ y

variable (R : Book S A κ)
def last (B : ℝ) (i : S) (x : κ → ℝ) : List A → κ → ℝ
  | [] => x
  | a::w => last B (Q.dest i a) (R.out B i a x) w

def visits (B : ℝ) (i : S) (x : κ → ℝ) : List A → Set (κ → ℝ)
  | [] => {x}
  | a::w => insert x (R.cuts B i a x ∪ visits B (Q.dest i a) (R.out B i a x) w)

theorem final_nn (B : ℝ) (i : S) (hx : 0 ≤ x) (w : List A) : 0 ≤ last Q R B i x w := by
  induction w generalizing i x with
  | nil => exact hx
  | cons a w ih => exact ih _ (R.nn _ _ _ _ hx)

theorem start_mem (B : ℝ) (i : S) (x : κ → ℝ) (w : List A) : x ∈ visits Q R B i x w := by
  cases w <;> simp [visits]

theorem visits_nn (B : ℝ) (i : S) (hx : 0 ≤ x) (w : List A) :
    ∀ y ∈ visits Q R B i x w, 0 ≤ y := by
  induction w generalizing i x with
  | nil => simpa [visits] using hx
  | cons a w ih =>
    intro y hy
    rw [visits,mem_insert_iff,mem_union] at hy
    rcases hy with rfl|hy|hy
    · exact hx
    · exact R.internal _ _ _ _ hx _ hy
    · exact ih _ (R.nn _ _ _ _ hx) _ hy

theorem last_join (B : ℝ) (i : S) (x : κ → ℝ) (u v : List A) :
    last Q R B i x (u++v) = last Q R B (Q.last i u) (last Q R B i x u) v := by
  induction u generalizing i x with
  | nil => rfl
  | cons a u ih => exact ih _ _

theorem visits_join (B : ℝ) (i : S) (x : κ → ℝ) (u v : List A) :
    visits Q R B i x (u++v) = visits Q R B i x u ∪
      visits Q R B (Q.last i u) (last Q R B i x u) v := by
  induction u generalizing i x with
  | nil =>
    simp only [List.nil_append,visits,Law.last,last]
    exact (union_eq_self_of_subset_left (singleton_subset_iff.mpr (start_mem Q R B i x v))).symm
  | cons a u ih =>
    simp only [List.cons_append,visits,Law.last,last,ih,union_assoc,insert_union]

theorem visit_prefix (B : ℝ) (i : S) (x : κ → ℝ) (w : List A) (j : ℕ) :
    last Q R B i x (w.take j) ∈ visits Q R B i x w := by
  have hh := visits_join Q R B i x (w.take j) (w.drop j)
  rw [List.take_append_drop] at hh
  rw [hh]
  exact Or.inr (start_mem ..)

def direct (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
    (b : (κ → ℝ) → (κ → ℝ)) : Book S A κ where
  out B i a x := step b (1/B^2) (B⁻¹ • X (Y i a)) x
  cuts _ _ _ _ := ∅
  nn _ _ _ _ _ := le_sup_left
  internal _ _ _ _ _ _ h := h.elim

theorem visit_direct (B : ℝ) (i : S) (x : κ → ℝ) (w : List A) :
    ∀ y ∈ visits Q (direct Y X b) B i x w, ∃ j ≤ w.length, y =
      last Q (direct Y X b) B i x (w.take j) := by
  induction w generalizing i x with
  | nil => simp [visits,last]
  | cons a w ih =>
    intro y hy
    rw [visits,mem_insert_iff,mem_union] at hy
    rcases hy with rfl|hy|hy
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · exact (show y ∈ (∅ : Set (κ → ℝ)) from hy).elim
    · obtain ⟨j,hj,h⟩ := ih _ _ _ hy
      exact ⟨j+1,Nat.succ_le_succ hj,h⟩

end RenewableSelfRevision.NonlinearBlock
