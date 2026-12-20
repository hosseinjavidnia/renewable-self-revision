import RenewableSelfRevision.HistoricalCore.S012_019

/-! S12.19. Time-expanded causal edges. New vertices denote role
occurrences, so retired occurrences are never available to a later event
unless that event has an actual prior parent edge. -/
namespace RenewableSelfRevision.HistoricalCore.Rooted

structure Event (R : Type*) where
  parents : Finset R
  child : R
  enabled : Bool

namespace Event
variable {R : Type*} [DecidableEq R]
open Finset

def advances (C : Finset R) (a : Event R) :=
  a.enabled = true ∧ ∃ x ∈ a.parents, x ∈ C

def paint (C : Finset R) (a : Event R) : Finset R :=
  if a.enabled = true ∧ (a.parents ∩ C).Nonempty then insert a.child C else C

theorem painted (C : Finset R) (a : Event R) (y : R) :
    y ∈ paint C a ↔ y ∈ C ∨ (advances C a ∧ y = a.child) := by
  have he : (a.enabled = true ∧ (a.parents ∩ C).Nonempty) ↔ advances C a := by
    simp [advances,Finset.Nonempty]
  unfold paint
  split
  · rename_i h
    simp [he.mp h,or_comm]
  rename_i h
  simp [mt he.mpr h]

def trace (C : Finset R) (L : List (Event R)) := L.foldl paint C

/-- Independent formulation via one causal path through the event word. -/
inductive Origin (C : Finset R) : List (Event R) → R → Prop
  | start {x} : x ∈ C → Origin C [] x
  | stay {w x} (a : Event R) : Origin C w x → Origin C (w ++ [a]) x
  | add {w x} (a : Event R) : a.enabled = true → x ∈ a.parents →
      Origin C w x → Origin C (w ++ [a]) a.child

theorem sound {C : Finset R} {L : List (Event R)} {x : R} (h : Origin C L x) :
    x ∈ trace C L := by
  induction h with
  | start h => exact h
  | stay a _ ih =>
    rw [trace,List.foldl_append,List.foldl_cons,List.foldl_nil,painted]
    exact .inl ih
  | add a h h' _ ih =>
    rw [trace,List.foldl_append,List.foldl_cons,List.foldl_nil,painted]
    exact .inr ⟨⟨h,_,h',ih⟩,rfl⟩

theorem complete {C : Finset R} {L : List (Event R)} {x : R} (h : x ∈ trace C L) :
    Origin C L x := by
  induction L using List.reverseRecOn generalizing x with
  | nil => exact .start h
  | append_singleton w a ih =>
    rw [trace,List.foldl_append,List.foldl_cons,List.foldl_nil,painted] at h
    rcases h with h | ⟨⟨ha,y,hy,h⟩,rfl⟩
    · exact .stay a (ih h)
    exact .add a ha hy (ih h)

def transfer (C : Finset R) (L : List (Event R)) (target : Finset R)
    (covered : Finset R → Bool) : Finset R :=
  if covered C then trace C L ∩ target else ∅

theorem throughout (C : Finset R) (L : List (Event R)) (target : Finset R)
    (covered : Finset R → Bool) (x : R) :
    x ∈ transfer C L target covered ↔ covered C = true ∧ Origin C L x ∧ x ∈ target := by
  have he : x ∈ trace C L ↔ Origin C L x := ⟨complete,sound⟩
  unfold transfer
  split
  · rename_i h; simp [h,he]
  · rename_i h; simp [h]

/-- A scaffold colours a relay inside a composite, never an unrelated
part that later works alone. A registered joint incorporation can instead
carry a source role even when its other parent was initially uncoloured. -/
theorem examples :
    let a : Event (Fin 4) := ⟨{0},1,true⟩
    let b : Event (Fin 4) := ⟨{2},3,true⟩
    let c : Event (Fin 4) := ⟨{1,2},3,true⟩
    let ok : Finset (Fin 4) → Bool := fun _ => true
    let B := transfer {0} [a] {1,2} ok
    B = {1} ∧ transfer B [b] {3} ok = ∅ ∧ transfer {1,2} [b] {3} ok = {3} ∧
    transfer B [c] {3} ok = {3} ∧ transfer B [c] {3} (fun _ => false) = ∅ := by decide

end Event
end RenewableSelfRevision.HistoricalCore.Rooted
