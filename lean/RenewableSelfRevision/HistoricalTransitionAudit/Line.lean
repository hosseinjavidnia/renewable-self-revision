import Mathlib.Data.Set.Finite.Lattice

namespace RenewableSelfRevision.HistoricalTransitionAudit.Line

variable {V : Type*} (R : V → V → Prop)

def generation : ℕ → V → Prop
  | 0,_ => True
  | n+1,x => ∃ y,R x y ∧ generation n y

theorem earlier {x : V} {n m : ℕ} (h : generation R n x) (le : m≤n) :
    generation R m x := by
  induction n generalizing m x with
  | zero => have : m=0 := by omega
            rw [this]
            exact trivial
  | succ n ih =>
    cases m with
    | zero => exact trivial
    | succ m =>
      obtain ⟨y,hy,hg⟩ := h
      exact ⟨y,hy,ih hg (by omega)⟩

theorem descendant (finite : ∀ x, {y | R x y}.Finite)
    {x : V} (h : ∀ n,generation R n x) : ∃ y,R x y ∧ ∀ n,generation R n y := by
  classical
  by_contra! h'
  have miss (y : {y | R x y}) : ∃ n,¬generation R n y := h' _ y.property
  choose k hk using miss
  letI : Fintype {y | R x y} := (finite x).fintype
  let N := Finset.univ.sup k
  obtain ⟨y,hy,hg⟩ := h (N+1)
  exact hk ⟨y,hy⟩ (earlier _ hg (Finset.le_sup (f:=k) (Finset.mem_univ _)))

theorem ray (finite : ∀ x, {y | R x y}.Finite) (x : V) :
    (∀ n,generation R n x) ↔ ∃ z : ℕ → V, z 0=x ∧ ∀ n,R (z n) (z (n+1)) := by
  constructor
  · intro hx
    let T := {y // ∀ n, generation R n y}
    have step (y : T) : ∃ z : T,R y z := by
      obtain ⟨r,h,h'⟩ := descendant R finite y.property
      exact ⟨⟨r,h'⟩,h⟩
    choose g hg using step
    let f : ℕ → T := Nat.rec (motive:=fun _ => T) ⟨x,hx⟩ (fun _ => g)
    exact ⟨fun n => (f n).1,rfl,fun n => hg (f n)⟩
  · rintro ⟨z,rfl,hz⟩ n
    suffices h : ∀ i, generation R n (z i) from h 0
    induction n with
    | zero => exact fun _ => trivial
    | succ n ih => exact fun i => ⟨_,hz i,ih (i+1)⟩

end RenewableSelfRevision.HistoricalTransitionAudit.Line
