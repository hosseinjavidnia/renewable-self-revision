import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic

namespace RenewableSelfRevision.HistoricalFormation.Guard

structure State where
  route : Option Bool
  ready : Bool
  healthy : Bool
  store : Nat

def core (z : Bool) : State := ⟨some z,true,true,2⟩

inductive Step (p z : Bool) : State → State → Prop where
  | change (r : Bool) :
      Step p z (core r) ⟨some (!r),false,true,1⟩
  | charge (u : Bool) (n : Nat) (h : n=1 ∨ n=2) :
      Step p z ⟨some z,u,true,n⟩ ⟨some z,u,true,n+1⟩
  | restore (b : Bool) (h : p=true) :
      Step p z ⟨some z,false,b,2⟩ ⟨some z,true,b,1⟩
  | mend (r : Option Bool) (u : Bool) :
      Step p z ⟨r,u,false,2⟩ ⟨r,u,true,1⟩
  | replace (u b : Bool) :
      Step p z ⟨none,u,b,2⟩ ⟨some z,u,b,1⟩

inductive Damage (z : Bool) : State → Prop where
  | lost : Damage z ⟨some z,false,true,2⟩
  | broken : Damage z ⟨some z,true,false,2⟩
  | absent : Damage z ⟨none,true,true,2⟩
  | spent : Damage z ⟨some z,true,true,1⟩

def feasible (p : Bool) :=
  ∀ z, (∀ x, Damage z x → Relation.ReflTransGen (Step p z) x (core z)) ∧
    Relation.ReflTransGen (Step p (!z)) (core z) (core (!z))

theorem safe {p z : Bool} {x y : State} (h : Step p z x y) :
    1 ≤ x.store ∧ x.store ≤ 3 ∧ 1 ≤ y.store ∧ y.store ≤ 3 := by
  cases h <;> simp [core]; omega

theorem switching (z : Bool) :
    Relation.ReflTransGen (Step true (!z)) (core z) (core (!z)) := by
  exact (((Relation.ReflTransGen.single (Step.change z)).tail
    (Step.charge false 1 (Or.inl rfl))).tail
    (Step.restore true rfl)).tail (Step.charge true 1 (Or.inl rfl))

theorem repair (z : Bool) (x : State) (h : Damage z x) :
    Relation.ReflTransGen (Step true z) x (core z) := by
  cases h
  · exact (Relation.ReflTransGen.single (Step.restore true rfl)).tail
      (Step.charge true 1 (Or.inl rfl))
  · exact (Relation.ReflTransGen.single (Step.mend (some z) true)).tail
      (Step.charge true 1 (Or.inl rfl))
  · exact (Relation.ReflTransGen.single (Step.replace true true)).tail
      (Step.charge true 1 (Or.inl rfl))
  · exact Relation.ReflTransGen.single (Step.charge true 1 (Or.inl rfl))

theorem irreversible {z : Bool} {x y : State} (h : Relation.ReflTransGen (Step false z) x y)
    (hx : x.ready = false) : y.ready = false := by
  induction h with
  | refl => exact hx
  | tail h s ih =>
    cases s <;> simp_all [core]

theorem separates (p : Bool) : feasible p ↔ p=true := by
  constructor
  · intro h
    cases p
    · have he := irreversible ((h true).1 _ (Damage.lost)) rfl
      contradiction
    rfl
  rintro rfl z
  exact ⟨repair z,switching z⟩

theorem net {A : Type*} [AddCommGroup A] (c d x y : A) :
    (y+c)-(x+c) = (y+d)-(x+d) := by abel

theorem sameRecord {A : Type*} {J : Bool → A} (h : J false=J true) :
    ¬ ∃ f : A → Prop, ∀ p, f (J p) ↔ feasible p := by
  rintro ⟨f,hf⟩
  have he := (hf false).mp (h.symm ▸ ((hf true).mpr ((separates true).mpr rfl)))
  exact Bool.false_ne_true ((separates false).mp he)

end RenewableSelfRevision.HistoricalFormation.Guard
