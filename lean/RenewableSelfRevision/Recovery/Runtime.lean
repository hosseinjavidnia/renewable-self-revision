import RenewableSelfRevision.Recovery.Incident
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open Outcome
variable (s : Bool)

def nominal (w : d.Ω) : Path n where
  sign := s
  flip := b
  signal := strobe i (d.frame b w)
  raceWon := d.best b w
  switched := false
  shockService := false
  held := d.ok b support w
  write := d.ok b execute w
  displacement := d.ok b mount w
  wrongService :=
    let a := issued (strobe i (d.frame b w)) && d.ok b execute w && d.ok b support w
    ((a == b) || w (b,.setting)) &&
      (match i with
       | .exchange => true
       | .catalyst => (((a && d.ok b mount w) == b) || w (b,.tip)))
  dispose := d.ok b disposal w
  regenerate := d.ok b apparatus w
  refuel := d.ok b reload w
  fitted := d.ok b paperwork w && decide (Gauge.positive d.offset (d.slopes b w)) &&
    decide (accepts (d.train b w))
  validate := d.ok b proof w && decide (cleared (d.evidence b w))
  receipt := fun j => d.receipt b j w

/- The physical responses to an extra change can have an arbitrary
joint law. The preassigned potential race still uses the first draw. -/
variable (shock : d.Ω → Path n)

def actual (w : d.Ω) : Path n :=
  if d.ok b quiet w then d.nominal b s w else
    {shock w with sign := s, flip := b, raceWon := d.best b w, switched := true}

theorem intact {w : d.Ω} (h : w ∉ d.incident b) :
    d.actual b s shock w = d.nominal b s w := by
  rw [actual,if_pos ((d.clean b h).1 quiet)]

theorem stable {w : d.Ω} (h : w ∉ d.incident b) :
    (d.actual b s shock w).signal = some b ∧
    ∀ j, ¬trouble i (d.actual b s shock w) j := by
  rw [d.intact b s shock h]
  obtain ⟨hl,hh,hj,ha,hv,hr⟩ := d.clean b h
  refine ⟨hh,?_⟩
  intro j
  fin_cases j <;>simp [trouble,nominal,hl,hh,hj,ha,hv,hr]

theorem switch :
    d.μ.real {w | (d.actual b s shock w).switched} ≤ ε/32 := by
  refine (measureReal_mono ?_).trans (d.absent b quiet)
  intro w h hh
  simp [actual,hh,nominal] at h

theorem signal :
    d.μ.real {w | (d.actual b s shock w).signal ≠ some b} ≤ ε := by
  refine (measureReal_mono ?_).trans (d.margin b)
  intro w h
  exact by_contra fun hh => h (d.stable b s shock hh).1

def install (s z : Bool) (response : d.Ω → Path n) :
    Cycle.Row i d.μ n s z where
  x := d.actual (xor s z) s response
  orientation w := by simp [actual,nominal];split <;> rfl
  changed w := by simp [actual,nominal];split <;> rfl
  rates := by
    have h : ∀ w, (d.actual (xor s z) s response w).raceWon = d.best (xor s z) w :=
      fun w => by rw [actual];split <;>rfl
    simp only [h]
    exact d.supported _
  interrupted := (d.switch _ _ _).trans (by linarith [d.small.2])
  costs j := by
    refine (measureReal_mono ?_).trans ((d.margin (xor s z)).trans ?_)
    · intro w hw
      exact by_contra fun hh => (d.stable _ _ _ hh).2 j hw.2
    fin_cases j <;>norm_num [limit] <;>linarith [d.small.2]

end Desk
end Tape
end RenewableSelfRevision.Recovery
