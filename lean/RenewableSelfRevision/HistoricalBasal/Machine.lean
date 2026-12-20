import RenewableSelfRevision.HistoricalBasal.Episode
import RenewableSelfRevision.HistoricalBasal.Scale

namespace RenewableSelfRevision.HistoricalBasal.Machine
open Relation HistoricalCore
/-- m=false is the packet-consuming switch of .33.
m=true is the lossless switch of .34. The last field records the process bit. -/
structure State where
  route : Option Bool
  u : Bool
  h : Bool
  store : Fin 4
  y : Bool

def core (z y : Bool) : State := ⟨some z,true,true,2,y⟩
def safe (m : Bool) (x : State) : Prop := 1 ≤ x.store.val ∧ (m → x.u ∨ x.h)

inductive Edge (m z r : Bool) : State → State → Prop
  | uptake (u y : Bool) : Edge m z r ⟨some z,u,true,1,y⟩ ⟨some z,u,true,2,y⟩
  | fill (u y : Bool) : Edge m z r ⟨some z,u,true,2,y⟩ ⟨some z,u,true,3,y⟩
  | flip (u y : Bool) (e : Fin 4) (hm : m) :
      Edge m z r ⟨some z,u,true,e,y⟩ ⟨some z,u,true,e,!y⟩
  | switch (c y h : Bool) (ok : m ∨ h) (enable : m → r) :
      Edge m z r ⟨some c,true,h,2,y⟩ ⟨some (!c),m,h,1,y⟩
  | extra (c y h : Bool) (hm : m) (hr : r) :
      Edge m z r ⟨some c,true,h,3,y⟩ ⟨some (!c),true,h,2,y⟩
  | restore (c : Option Bool) (y h : Bool) (ok : m → h) (enable : m ∨ r) :
      Edge m z r ⟨c,false,h,2,y⟩ ⟨c,true,h,1,y⟩
  | repair (c : Option Bool) (y u : Bool) (ok : m → u) :
      Edge m z r ⟨c,u,false,2,y⟩ ⟨c,u,true,1,y⟩
  | replace (c y u h : Bool) (ok : m → h) (fit : m ∨ c=z) :
      Edge m z r ⟨none,u,h,2,y⟩ ⟨some c,u,h,1,y⟩

theorem ledger {m z r : Bool} {x w : State} (h : Edge m z r x w) :
    (x.route = some z ∧ x.h ∧ w.store.val = x.store.val+1) ∨
    (m ∧ x.route = some z ∧ x.h ∧ w.store = x.store ∧ w.y = !x.y) ∨
    (2 ≤ x.store.val ∧ w.store.val + 1 = x.store.val) := by
  cases h <;> simp [*]

theorem retained {m z r : Bool} {x w : State} (h : Edge m z r x w) (hs : safe m x) :
    safe m w := by
  cases h <;> simp [safe] at * <;> grind

def damage (z y : Bool) : Fin 4 → State
  | 0 => ⟨some z,false,true,2,y⟩
  | 1 => ⟨some z,true,false,2,y⟩
  | 2 => ⟨none,true,true,2,y⟩
  | 3 => ⟨some z,true,true,1,y⟩

theorem returns (m z y : Bool) (d : Fin 4) :
    safe m (damage z y d) ∧ ReflTransGen (Edge m z true) (damage z y d) (core z y) := by
  constructor
  · fin_cases d <;> simp [safe,damage]
  fin_cases d
  · exact .head (.restore _ _ _ (fun _ => rfl) (.inr rfl)) (.single (.uptake _ _))
  · exact .head (.repair _ _ _ (fun _ => rfl)) (.single (.uptake _ _))
  · exact .head (.replace z _ _ _ (fun _ => rfl) (.inr rfl)) (.single (.uptake _ _))
  · exact .single (.uptake _ _)

theorem crossing (m z y : Bool) :
    Edge m (!z) true (core z y) ⟨some (!z),m,true,1,y⟩ ∧
    ReflTransGen (Edge m (!z) true) ⟨some (!z),m,true,1,y⟩ (core (!z) y) := by
  refine ⟨.switch z y true (.inr rfl) (fun _ => rfl),?_⟩
  cases m
  · exact .head (.uptake _ _)
      (.head (.restore _ _ _ (fun _ => rfl) (.inr rfl)) (.single (.uptake _ _)))
  exact .single (.uptake _ _)

theorem exhausted (z y : Bool) {w : State}
    (h : ReflTransGen (Edge false z false) (damage z y 0) w) : w.u = false := by
  induction h with
  | refl => rfl
  | tail _ h ih => cases h <;> simp_all

theorem stuck (z y : Bool) {w : State}
    (h : ReflTransGen (Edge true (!z) false) (core z y) w) : w.route = some z := by
  induction h with
  | refl => rfl
  | tail _ h ih => cases h <;> simp_all

theorem noCore (z y v : Bool) :
    ¬ ReflTransGen (Edge false z false) (damage z y 0) (core z v) ∧
    ¬ ReflTransGen (Edge true (!z) false) (core z y) (core (!z) v) := by
  constructor
  · intro h
    cases exhausted _ _ h
  intro h
  have hx := stuck _ _ h
  cases z <;> simp [core] at hx

theorem same {X A : Type*} [Fintype X] (C D : Test X A)
    (he : C.eligible = D.eligible) (hg : C.ask = D.ask) (hs : C.step = D.step) :
    C.core = D.core := by
  have h : C = D := by cases C;cases D;simp_all
  rw [h]

end RenewableSelfRevision.HistoricalBasal.Machine
