import RenewableSelfRevision.NonlinearBlock.Parts

/-! The interpolation error of a partial word has a size-independent
bound before scaling, even when the clock tick precedes the final debit. -/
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

variable (U : S → A → Items κ) (b : (κ → ℝ) → (κ → ℝ))

omit [Fintype κ] in
theorem ticks_append (v u : Items κ) : ticks (v++u) = ticks v + ticks u := by
  simp [ticks]

omit [Fintype κ] in
theorem total_append (v u : Items κ) : total (v++u) = total v + total u := by
  simp [total]

omit [Fintype κ] in
theorem ticks_le (v : Items κ) (j : ℕ) : ticks (v.take j) ≤ ticks v := by
  have he := ticks_append (v.take j) (v.drop j)
  rw [List.take_append_drop] at he
  omega

variable (ht : ∀ i j, ticks (U i j) = 1) (he : ∀ i j, total (U i j) = X (Y i j))

include ht
omit [Fintype κ] [Fintype S] in
theorem length (i : S) (w : List A) : ticks (flatten Q U i w) = w.length := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [flatten,ticks_append,ht,ih,List.length_cons,Nat.add_comm]

omit [Fintype κ] [Fintype S] in
theorem single (i : S) (w : List A) (v : ℕ × (κ → ℝ)) (hv : v ∈ flatten Q U i w) :
    v.1 ≤ 1 := by
  have h (u : Items κ) (h : v ∈ u) : v.1 ≤ ticks u := by
    induction u with
    | nil => simp at h
    | cons j u ih =>
      rw [ticks,List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h'
      · exact Nat.le_add_right _ _
      · exact (ih h').trans (Nat.le_add_left _ _)
  induction w generalizing i with
  | nil => simp [flatten] at hv
  | cons a w ih =>
    rw [flatten,List.mem_append] at hv
    exact hv.elim (fun h' => (h _ h').trans_eq (ht i a)) (fun h' => ih _ h')

include he
theorem approximation :
    ∃ C : ℝ, 0 < C ∧ ∀ i w, ∀ j ≤ (flatten Q U i w).length,
      let v := (flatten Q U i w).take j
      dist (total v) (X (Q.partialSum Y i w (ticks v))) ≤ C := by
  let f := fun p : (i : S) × (j : A) × Fin ((U i j).length+1) =>
    let v := (U p.1 p.2.1).take p.2.2.val
    dist (total v) (if ticks v = 0 then 0 else X (Y p.1 p.2.1))
  obtain ⟨C,hC,h⟩ := finite_bound f
  refine ⟨C,hC,?_⟩
  intro i w
  induction w generalizing i with
  | nil =>
    intro j _
    simpa [flatten,ticks,total,partialSum,accumulated] using hC.le
  | cons a w ih =>
    intro j hj
    dsimp only [flatten] at hj ⊢
    rw [List.length_append] at hj
    by_cases hj' : j ≤ (U i a).length
    · rw [List.take_append_of_le_length hj']
      have hb := (le_abs_self _).trans (h ⟨i,a,⟨j,Nat.lt_succ.mpr hj'⟩⟩)
      change dist (total ((U i a).take j)) (if ticks ((U i a).take j) = 0 then 0 else X (Y i a)) ≤ C at hb
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((ticks_le (U i a) j).trans_eq (ht i a)) with hz | hz
      · simpa [hz,partialSum,accumulated] using hb
      · simpa [hz,partialSum,accumulated] using hb
    · rw [List.take_append,List.take_of_length_le (by omega : (U i a).length ≤ j),
        ticks_append,ht,Nat.one_add,total_append,he,partialSum,List.take_succ_cons,accumulated,
        map_add,dist_add_left]
      exact ih _ _ (by omega)

end Parts
end RenewableSelfRevision.NonlinearBlock
