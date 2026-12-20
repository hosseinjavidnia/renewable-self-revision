import RenewableSelfRevision.ReadoutAudit.Compare
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

variable {H : Type}

abbrev Live (d : Desk i n ε α τ) (H : Type) := d.Cache × Bool × H

/-- At the prepared station H may contain every other retained word,
mark and receipt. After a successful terminal demand with failed closure
we still store an actual live successor. -/
structure Meter (d : Desk i n ε α τ) (ν : Measure Z) (A H : Type) where
  proj : Bool → Z → d.Ω
  marginal : ∀ b E, ν.real ((proj b) ⁻¹' E) = d.μ.real E
  shock : Live d H → Bool → Z → Path n
  update : Live d H → Bool → Z → H
  obstruction : Live d H → Bool → Z → Live d H
  turn : Live d H → Bool → A → Bool
  release : Live d H → Bool → A → Bool
  distinct : ∀ x y a, ¬ Desk.agrees i y (turn x y a) (release x y a)
  after : Live d H → Bool → A → Bool → Z → Option (Live d H)
  engine : ∀ x y a z u, after x y a y z = some u → proj y z ∉ d.incident y →
    d.endpoint y (turn x y a) (release x y a) (proj y z)

namespace Meter
variable (M : Meter d ν A H) (x : Live d H)
omit [IsProbabilityMeasure ν]

def selected (b : Bool) (z : Z) :=
  d.actual b x.1.1 (fun _ => M.shock x b z) (M.proj b z)

def step (b : Bool) (z : Z) : Live d H :=
  if completed i (outcome i (M.selected x b z)) then
    (d.update x.1 b (M.proj b z),true,M.update x b z)
  else M.obstruction x b z

def truth (b : Bool) (z : Z) : Option (Live d H) :=
  if point i (M.selected x b z) then some (M.step x b z) else none

def ready (x : Live d H) := x.2.1

theorem alive (b : Bool) (z : Z) :
    (M.truth x b z).isSome = point i (M.selected x b z) := by
  simp [truth];split <;>simp_all

theorem retained (b : Bool) (z : Z) (h : point i (M.selected x b z))
    (hf : ¬completed i (outcome i (M.selected x b z))) :
    M.truth x b z = some (M.obstruction x b z) := by
  simp [truth,h,step,hf]

theorem paid (b : Bool) (z : Z) (hz : M.proj b z ∈ d.goal x.1.1 (d.allReport x.1.1 b) b) :
    M.truth x b z = some (d.update x.1 b (M.proj b z),true,M.update x b z) := by
  have hh : completed i (outcome i (M.selected x b z)) := by
    change completed i (outcome i (d.run x.1.1 (fun _ _ => M.shock x b z) b (M.proj b z)))
    rw [←d.uninterrupted b x.1.1 (d.allReport x.1.1 b) _ _ hz]
    exact hz
  have he : point i (M.selected x b z) := hh.2.2.2.2.1
  simp [truth,he,step,hh]

theorem active (b : Bool) (z : Z) (hz : z ∈ win (M.truth x b) (fun _ => true)) :
    M.proj b z ∈ d.matchRace b ∪ d.incident b := by
  obtain ⟨u,hu,_⟩ := hz
  have hw : point i (M.selected x b z) := by rw [←M.alive,hu];rfl
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have he := (wiring i (M.selected x b z)).mandatory hw
  rw [selected,d.intact _ _ _ hn] at he
  change d.best b (M.proj b z) ∨ false = true at he
  exact he.resolve_right Bool.false_ne_true

end Meter
end RenewableSelfRevision.ReadoutAudit

