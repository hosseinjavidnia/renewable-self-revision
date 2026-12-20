import RenewableSelfRevision.HistoricalFormation.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Pi.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit.Ledger
open RenewableSelfRevision.HistoricalFormation.Guard
variable {x y : State} {p z : Bool}

inductive Form where
  | route (i : Option Bool)
  | ready (b : Bool)
  | healthy (b : Bool)
  | work (b : Bool)
  | packet (b : Bool)
  | ticket (b : Bool)
  | missing
deriving DecidableEq

abbrev Count := Form → ℤ

def gain (x y : State) : Prop := x.ready = false ∧ y.ready = true

instance (x y : State) : Decidable (gain x y) := by unfold gain; infer_instance

def units (x : State) (packet ticket : ℤ) (side : Bool) : Count
  | .route r => if x.route = r then 1 else 0
  | .ready b => if x.ready = b then 1 else 0
  | .healthy b => if x.healthy = b then 1 else 0
  | .work true => x.store
  | .work false => 3 - (x.store:ℤ)
  | .packet b => if b=side then packet else 0
  | .ticket b => if b=side then ticket else 0
  | .missing => 0

def deposit (x y : State) : ℤ := if x.store < y.store then 1 else 0
def issue (x y : State) : ℤ := if gain x y then 1 else 0
def input (x y : State) := units x (deposit x y) (issue x y) true
def output (x y : State) := units y (deposit x y) (issue x y) false

def spectator (p z : Bool) (x y : State) : Count := fun f =>
  if gain x y ∧ f = (if p then .route (some z) else .missing) then 1 else 0

def take (p z : Bool) (x y : State) : Count := fun f =>
  max (input x y f-output x y f) 0 + spectator p z x y f
def put (p z : Bool) (x y : State) : Count := fun f =>
  max (output x y f-input x y f) 0 + spectator p z x y f

def delta (p z : Bool) (x y : State) : Count := put p z x y-take p z x y

theorem balance (p z : Bool) (x y : State) :
    delta p z x y = output x y-input x y := by
  ext f
  simp only [delta,put,take,Pi.sub_apply]
  omega

theorem noNegative (hx : x.store ≤ 3) (y : State) (f : Form) : 0 ≤ input x y f := by
  cases f <;> simp [input,units,deposit,issue] <;> (repeat' first | omega | split)

theorem noNegativeOut (hy : y.store ≤ 3) (x : State) (f : Form) : 0 ≤ output x y f := by
  cases f <;> simp [output,units,deposit,issue] <;> (repeat' first | omega | split)

def active (p z : Bool) (x y : State) :=
  Step true z x y ∧ ∀ f, take p z x y f ≤ input x y f

theorem projection (h : Step p z x y) :
    Step true z x y ∧ (gain x y → p = true ∧ x.route = some z ∧ y.route = some z) := by
  cases h with
  | change r => exact ⟨Step.change _,by simp [gain,core]⟩
  | charge u n h' => exact ⟨Step.charge _ _ h',by cases u <;> simp [gain]⟩
  | restore b hp => exact ⟨Step.restore _ rfl,fun _ => ⟨hp,rfl,rfl⟩⟩
  | mend r u => exact ⟨Step.mend _ _,by cases u <;> simp [gain]⟩
  | replace u b => exact ⟨Step.replace _ _,by cases u <;> simp [gain]⟩

theorem support : active p z x y ↔ Step p z x y := by
  constructor
  · rintro ⟨h,hf⟩
    cases p with
    | true => exact h
    | false =>
      cases h with
      | change r => exact Step.change _
      | charge u n h' => exact Step.charge _ _ h'
      | restore b _ => specialize hf .missing; norm_num [take,input,output,units,spectator,gain] at hf
      | mend r u => exact Step.mend _ _
      | replace u b => exact Step.replace _ _
  intro h
  have hp := projection h
  refine ⟨hp.1,fun f => ?_⟩
  have hx := noNegative (safe h).2.1 y f
  have hy := noNegativeOut (safe h).2.2.2 x f
  unfold take spectator
  by_cases hf : gain x y ∧ f = (if p then .route (some z) else .missing)
  · rw [if_pos hf]
    obtain ⟨he,hx,hy⟩ := hp.2 hf.1
    rw [hf.2,he]
    norm_num [input,output,units,hx,hy]
  rw [if_neg hf]
  omega

theorem paid (h : active p z x y) (f : Form) :
    0 ≤ take p z x y f ∧ take p z x y f ≤ input x y f ∧ 0 ≤ put p z x y f ∧
      input x y f-take p z x y f+put p z x y f = output x y f := by
  have he := congrFun (balance p z x y) f
  simp only [delta,Pi.sub_apply] at he
  refine ⟨?_,h.2 f,?_,by omega⟩ <;> simp only [take,put,spectator] <;> omega

def mass (v : Count) :=
  v (.route none) + v (.route (some false)) + v (.route (some true)) +
  v (.ready false) + v (.ready true) + v (.healthy false) + v (.healthy true) +
  v (.work false) + v (.work true) + v (.packet false) + v (.packet true) +
  v (.ticket false) + v (.ticket true) + v .missing

theorem massUnits (x : State) (a b : ℤ) (s : Bool) : mass (units x a b s) = 6+a+b := by
  have hr : (if x.route = none then (1:ℤ) else 0) +
      (if x.route = some false then 1 else 0) + (if x.route = some true then 1 else 0) = 1 := by
    rcases x.route with _|r; · decide
    cases r <;> decide
  rw [mass]
  simp only [units,hr]
  cases x.ready <;> cases x.healthy <;> cases s <;> simp <;> omega

theorem conservative (x y : State) : mass (input x y) = mass (output x y) := by
  rw [input,output,massUnits,massUnits]

/-- Values in quarter-work units. -/
def energy (v : Count) : ℤ :=
  v (.route (some false)) + v (.route (some true)) + v (.ready true) + v (.healthy true) +
    4*v (.work true) + 8*v (.packet true)

theorem downhill (h : Step p z x y) :
    energy (output x y) < energy (input x y) := by
  cases h with
  | change r => cases r <;> norm_num [core,energy,output,input,units,deposit]
  | charge u n hn =>
    rcases hn with rfl|rfl <;> cases z <;> norm_num [energy,output,input,units,deposit] <;> omega
  | restore b _ => cases z <;> norm_num [energy,output,input,units,deposit] <;> omega
  | mend r u => norm_num [energy,output,input,units,deposit]; omega
  | replace u b => cases z <;> norm_num [energy,output,input,units,deposit] <;> omega

theorem paidOrCharged (h : Step p z x y) :
    y.store+1 = x.store ∨ (x.store+1=y.store ∧ x.route=some z ∧ x.healthy=true) := by
  cases h <;> simp [core]

theorem diagnosticBalance (h : Damage z x) :
    1 ≤ x.store ∧ x.store ≤ 2 ∧ energy (output (core z) x) < energy (input (core z) x) := by
  cases h <;> cases z <;> norm_num [energy,output,input,units,deposit,core] <;> decide

end RenewableSelfRevision.HistoricalGradientAudit.Ledger
