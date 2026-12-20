import RenewableSelfRevision.HistoricalGradientAudit.Generator

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit.Ledger
open RenewableSelfRevision.HistoricalFormation.Guard
variable {x y : State} {p z : Bool}

open Relation
open RenewableSelfRevision.Predictor (flow)
open scoped Matrix Matrix.Norms.Operator Classical

def arc (p : Bool) (x y : State) := ∃ z, Step p z x y

theorem noBypass (h : ReflTransGen (arc false) x y) (hx : x.ready = false) :
    y.ready = false := by
  induction h with
  | refl => exact hx
  | tail h s ih =>
    obtain ⟨z,hz⟩ := s
    exact irreversible (ReflTransGen.single hz) ih

theorem switchNecessary (z : Bool) (p : Bool) (x : State)
    (h : ReflTransGen (Step p (!z)) (core z) x) :
    x.route = some z ∨ ∃ u v,
      ReflTransGen (Step p (!z)) (core z) u ∧
      Step p (!z) u v ∧ u = core z ∧ v = ⟨some (!z),false,true,1⟩ ∧
      ReflTransGen (Step p (!z)) v x := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail a b h e ih =>
    rcases ih with ha|⟨u,v,hu,hv,he,hf,hg⟩
    · cases e with
      | change r =>
        have hr : r = z := Option.some.inj ha
        subst r
        exact Or.inr ⟨_,_,h,Step.change _,rfl,rfl,.refl⟩
      | charge u n hn => exact Or.inl ha
      | restore b hp => exact Or.inl ha
      | mend r u => exact Or.inl ha
      | replace u b => contradiction
    exact Or.inr ⟨u,v,hu,hv,he,hf,hg.tail e⟩

theorem needsSwitch (z p : Bool) (h : ReflTransGen (Step p (!z)) (core z) (core (!z))) :
    Step p (!z) (core z) ⟨some (!z),false,true,1⟩ ∧
      ReflTransGen (Step p (!z)) ⟨some (!z),false,true,1⟩ (core (!z)) := by
  obtain ⟨u,v,_,he,rfl,rfl,hg⟩ := (switchNecessary _ _ _ h).resolve_left (by cases z <;> decide)
  exact ⟨he,hg⟩

def depositEnabled (p z : Bool) (x : State) := ∃ y, Step p z x y ∧ x.store < y.store

theorem switchSupport (z p : Bool) :
    ¬depositEnabled p (!z) (core z) ∧
    depositEnabled p (!z) ⟨some (!z),false,true,1⟩ ∧
    Step p (!z) (core z) ⟨some (!z),false,true,1⟩ := by
  refine ⟨?_,⟨_,Step.charge false 1 (Or.inl rfl),by norm_num⟩,Step.change _⟩
  rintro ⟨y,hy,hg⟩
  have he := (paidOrCharged hy).resolve_left (by omega)
  have hc : z = !z := Option.some.inj he.2.1
  cases z <;> contradiction

def certified (p : Bool) (t : ℝ) :=
  ∀ z, (∀ x, Damage z x →
    0 < flow (generator p z) t (node x) (node (core z))) ∧
    0 < flow (generator p (!z)) t (node (core z)) (node (core (!z)))

theorem timedDecision {t : ℝ} (ht : 0 < t) (p : Bool) : certified p t ↔ feasible p := by
  have hm (z : Bool) : (node (core z)).val = core z := node_val (by norm_num [core])
  unfold certified feasible
  simp_rw [timed ht,hm]
  apply forall_congr'
  intro z
  apply and_congr_left'
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [node_val (show x.store ≤ 3 by have := (diagnosticBalance hx).2.1; omega)]

theorem positiveWindow {t : ℝ} (ht : 0 < t) (p : Bool) :
    certified p t ↔ p = true := (timedDecision ht p).trans (separates p)

/-- A finite candidate table. It retains both endpoint ledgers in addition
    to work, charges, and the net column. It deliberately omits spectator sites. -/
structure Row where
  listed : Prop
  intrinsic : ℤ
  incoming : Count
  outgoing : Count
  column : Count
  level : ℤ
  credit : ℤ
  difference : ℤ

def record (p z : Bool) (i j : Node) : Row :=
  ⟨Step true z i.val j.val,1,input i.val j.val,output i.val j.val,
    delta p z i.val j.val,i.val.store,deposit i.val j.val,
    energy (input i.val j.val)-energy (output i.val j.val)⟩

theorem commonRecord : record false = record true := by
  funext z i j
  rw [record,record,balance,balance]

theorem admissible {i j : Node} (h : (record p z i j).listed) :
    0 < (record p z i j).intrinsic ∧
    0 < (record p z i j).difference ∧
    mass (record p z i j).incoming = mass (record p z i j).outgoing ∧
    (record p z i j).column = (record p z i j).outgoing - (record p z i j).incoming ∧
    ((j.val.store+1 = i.val.store) ∨
      (i.val.store+1 = j.val.store ∧ i.val.route = some z ∧ i.val.healthy = true)) := by
  change Step true z i.val j.val at h
  exact ⟨by change (0:ℤ)<1; norm_num,sub_pos.mpr (downhill h),conservative _ _,balance _ _ _ _,paidOrCharged h⟩

theorem implements {i j : Node} (p z : Bool) :
    (0 < rates p z i j ↔ (record p z i j).listed ∧
      ∀ f, take p z i.val j.val f ≤ (record p z i j).incoming f) := by
  change 0 < rates p z i j ↔ active p z i.val j.val
  rw [support,rateLaw]
  split <;> simp_all

theorem underdetermined {t : ℝ} (ht : 0 < t) :
    ¬∃ f : (Bool → Node → Node → Row) → Prop, ∀ p, f (record p) ↔ certified p t := by
  rintro ⟨f,h⟩
  exact sameRecord (J:=record) commonRecord ⟨f,fun p => (h p).trans (timedDecision ht p)⟩

end RenewableSelfRevision.HistoricalGradientAudit.Ledger
