import RenewableSelfRevision.NonlinearBlock.Motion

/-! Every edge quotes ordered debits and carries one clock tick.
The tick can be any subtransaction, including an isolated zero entry. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

namespace Parts
open Markov.Law
abbrev Items (κ : Type*) := List (ℕ × (κ → ℝ))
variable (U : S → A → Items κ) (b : (κ → ℝ) → (κ → ℝ))

def total (v : Items κ) := (v.map Prod.snd).sum
def ticks (v : Items κ) := (v.map Prod.fst).sum
def flatten (i : S) : List A → Items κ
  | [] => []
  | a::w => U i a ++ flatten (Q.dest i a) w

def applyPart (B : ℝ) (x : κ → ℝ) (a : ℕ × (κ → ℝ)) :=
  step b (a.1/B^2) (B⁻¹ • a.2) x

def points (B : ℝ) (x : κ → ℝ) (v : Items κ) :=
  {y | ∃ n ≤ v.length, y = (v.take n).foldl (applyPart b B) x}

omit [Fintype κ] in
theorem paid (v : Items κ) (hx : 0 ≤ x) : 0 ≤ v.foldl (applyPart b B) x := by
  induction v generalizing x with
  | nil => exact hx
  | cons _ _ ih => exact ih le_sup_left

def ordered : Book S A κ where
  out B i a x := (U i a).foldl (applyPart b B) x
  cuts B i a x := points b B x (U i a)
  nn _ _ _ _ hx := paid _ _ hx
  internal _ _ _ _ hx _ h := by obtain ⟨_,_,rfl⟩ := h; exact paid _ _ hx

omit [Fintype κ] in
theorem points_append (B : ℝ) (x : κ → ℝ) (v u : Items κ) :
    points b B x (v++u) =
      points b B x v ∪ points b B (v.foldl (applyPart b B) x) u := by
  ext y
  simp only [points,mem_setOf,mem_union,List.length_append]
  constructor
  · rintro ⟨n,hn,rfl⟩
    by_cases h : n ≤ v.length
    · exact .inl ⟨_,h,by rw [List.take_append_of_le_length h]⟩
    · right
      refine ⟨n-v.length,by omega,?_⟩
      rw [List.take_append,List.take_of_length_le (by omega : v.length ≤ n),List.foldl_append]
  · rintro (⟨n,hn,rfl⟩|⟨n,hn,rfl⟩)
    · exact ⟨n,by omega,by rw [List.take_append_of_le_length hn]⟩
    · exact ⟨v.length+n,by omega,by rw [List.take_length_add_append,List.foldl_append]⟩

omit [Fintype κ] [Fintype S] in
theorem record (B : ℝ) (i : S) (x : κ → ℝ) (w : List A) :
    last Q (ordered U b) B i x w = (flatten Q U i w).foldl (applyPart b B) x ∧
    visits Q (ordered U b) B i x w = points b B x (flatten Q U i w) := by
  induction w generalizing i x with
  | nil => simp [last,visits,points,flatten]
  | cons a w ih =>
    rw [last,visits,flatten,List.foldl_append,points_append]
    obtain ⟨h,h'⟩ := ih (Q.dest i a) ((ordered U b).out B i a x)
    rw [h,h']
    exact ⟨rfl,insert_eq_of_mem (Or.inl ⟨0,Nat.zero_le _,rfl⟩)⟩

omit [Fintype κ] [Fintype S] in
theorem records (B : ℝ) (i : S) (x : κ → ℝ) (w : List A) :
    let v := flatten Q U i w
    Records Q (ordered U b) B i x w v.length
      (fun j => (v.take j).foldl (applyPart b B) x) := by
  obtain ⟨h,h'⟩ := record Q U b B i x w
  exact ⟨rfl,by dsimp only; rw [List.take_length,h],fun p => by rw [h']; rfl⟩

end Parts
end RenewableSelfRevision.NonlinearBlock
