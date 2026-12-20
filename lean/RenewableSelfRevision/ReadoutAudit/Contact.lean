import RenewableSelfRevision.ReadoutAudit.Clock
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]


variable {H : Type}
open Guard

/-- On the original orientation the two terminal races retain the
incumbent upon an empty socket. A failed clock or missing tip can block
movement. The rival pays all other costs through settle. -/
def hit (d : Desk i n ε α τ) (b w p : Bool) (z : d.Ω) :=
  let written := w && d.ok b execute z
  let moved := d.override b p z && d.ok b execute z
  d.ok b support z && d.best b z && ((written == b) || d.other b z) &&
    match i with
    | .catalyst => (moved == b) || d.cold b z
    | .exchange => true

theorem necessary (d : Desk i n ε α τ) (b w p : Bool) (z : d.Ω)
    (hh : hit d b w p z) (hc : z ∉ d.incident b) :
    d.endpoint b w p z := by
  have he := (d.clean b hc).1 execute
  cases i <;>simp [hit,Desk.endpoint,he] at hh ⊢ <;>tauto

structure Apparatus (d : Desk i n ε α τ) (ν : Measure Z) (A H : Type) where
  proj : Bool → Z → d.Ω
  marginal : ∀ b E, ν.real ((proj b) ⁻¹' E) = d.μ.real E
  shock : Live d H → Bool → Z → Path n
  update : Live d H → Bool → Z → H
  obstruction : Live d H → Bool → Z → Live d H
  turn : Live d H → Bool → A → Bool
  release : Live d H → Bool → A → Bool
  distinct : ∀ x y a, ¬ Desk.agrees i y (turn x y a) (release x y a)
  settle : Live d H → Bool → A → Bool → Z → Option (Live d H)

variable {d : Desk i n ε α τ}
namespace Apparatus
variable (K : Apparatus d ν A H)
omit [IsProbabilityMeasure ν] in
def run : Meter d ν A H where
  proj := K.proj
  marginal := K.marginal
  shock := K.shock
  update := K.update
  obstruction := K.obstruction
  turn := K.turn
  release := K.release
  distinct := K.distinct
  after x y a b z :=
    if ¬d.ok b quiet (K.proj b z) ∨ hit d b (K.turn x y a) (K.release x y a) (K.proj b z)
    then K.settle x y a b z else none
  engine := by
    intro x y a z u h hc
    split at h
    · exact necessary _ _ _ _ _ (Or.resolve_left ‹_ ∨ _› (not_not.mpr ((d.clean y hc).1 quiet))) hc
    contradiction

end Apparatus
end RenewableSelfRevision.ReadoutAudit

