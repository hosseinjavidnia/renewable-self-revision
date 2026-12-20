import RenewableSelfRevision.Recovery.Outcome
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Outcome

/-- Potential terminal race sampled at the highest available setting.
Wrong-setting credit is nested under it by the same uniform draw. -/
structure Path (m : ℕ) where
  sign : Bool
  flip : Bool
  signal : Option Bool
  raceWon : Bool
  switched : Bool
  shockService : Bool
  held : Bool
  write : Bool
  displacement : Bool
  wrongService : Bool
  dispose : Bool
  regenerate : Bool
  refuel : Bool
  fitted : Bool
  validate : Bool
  receipt : Fin m → Bool

def issued (v : Option Bool) := v == some true

def act {m : ℕ} (_i : Plant) (p : Path m) :=
  issued p.signal && p.write && p.held

def move {m : ℕ} (i : Plant) (p : Path m) :=
  match i with
  | .catalyst => act i p && p.displacement
  | .exchange => false

def hit {m : ℕ} (i : Plant) (p : Path m) :=
  (act i p == p.flip) && (move i p == match i with
    | .catalyst => p.flip
    | .exchange => false)

def point {m : ℕ} (i : Plant) (p : Path m) : Bool :=
  p.held && p.signal.isSome &&
    (if p.switched then p.shockService else p.raceWon && (hit i p || p.wrongService))

def assess {m : ℕ} (p : Path m) := decide (∀ j, p.receipt j)
def fitted {m : ℕ} (i : Plant) (p : Path m) :=
  act i p && p.fitted && assess p && p.validate

def outcome {m : ℕ} (i : Plant) (p : Path m) : Attempt where
  sign := p.sign
  flip := p.flip
  signal := p.signal
  raceWon := p.raceWon
  switched := p.switched
  lost := !p.held
  failed := issued p.signal && (!p.write || (match i with
    | .catalyst => !p.displacement
    | .exchange => false))
  moved := (move i p).toNat
  assessed := (move i p).toNat
  intact := true
  released := act i p
  installed := xor p.sign (act i p)
  pilot := move i p
  service := point i p
  clean := p.dispose
  apparatus := p.regenerate
  work := p.refuel
  newRecord := fitted i p
  validated := !(act i p) || fitted i p

variable {m : ℕ}

theorem passes {p : Path m} (h : clear (outcome i p)) :
    p.signal = some p.flip ∧ p.switched = false ∧ p.held ∧
    act i p = p.flip ∧ hit i p = true ∧
    (move i p).toNat = mandatory i p.flip ∧
    (i = .catalyst → p.flip → move i p) := by
  simp only [clear,outcome] at h
  obtain ⟨hs,hp,hl,hf⟩ := h
  have he : p.held = true := by simpa using hl
  have hu : p.switched = false := by simpa using hs
  refine ⟨hp,hu,he,?_⟩
  cases i <;> cases hb : p.flip <;>
    simp [act,move,hit,mandatory,issued,hp,hb,he] at hf ⊢
  all_goals aesop

theorem wiring (i : Plant) (p : Path m) : Wiring i (outcome i p) := by
  constructor
  · intro h
    obtain ⟨_,_,_,ha,_,hm,hp⟩ := passes h
    exact ⟨hm,rfl,rfl,ha,by simp [outcome,ha],hp⟩
  · intro h hr
    obtain ⟨hs,hu,hh,_,ht,_⟩ := passes h
    change p.raceWon = true at hr
    simp [outcome,point,hh,hs,hu,hr,ht]
  intro h
  change p.raceWon ∨ p.switched
  change point i p = true at h
  cases he : p.switched <;> simp [point,he] at h ⊢
  tauto

theorem no_receipt {p : Path m} (h : ¬∀ j, p.receipt j)
    (hi : act i p) : ¬(outcome i p).newRecord ∧ ¬(outcome i p).validated := by
  simp [outcome,fitted,assess,h,hi]

theorem unchanged {p : Path m} (w : Fin m → Bool) :
    let q := {p with receipt := w}
    point i q = point i p ∧ (outcome i q).installed = (outcome i p).installed ∧
    (outcome i q).moved = (outcome i p).moved :=
  ⟨rfl,rfl,rfl⟩

theorem changed {p : Path m} (h : completed i (outcome i p)) (hb : p.flip) :
    (∀ j, p.receipt j) ∧ p.fitted ∧ p.validate ∧ act i p ∧ point i p ∧
    p.dispose ∧ p.regenerate ∧ p.refuel := by
  obtain ⟨hp,_,ha,_,he,_,hr,hu,hc,_⟩ := flip h hb
  simp only [outcome,fitted,Bool.and_eq_true,assess,decide_eq_true_eq] at he
  exact ⟨he.1.2,he.1.1.2,he.2,ha,hp,hc,hr,hu⟩

end Outcome
end RenewableSelfRevision.Recovery
