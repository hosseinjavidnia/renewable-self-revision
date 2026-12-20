import RenewableSelfRevision.ReadoutAudit.Early
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

variable {H : Type} [Fintype H] [Fintype A] [Finite Z] [MeasurableSingletonClass Z]
variable {N M : ℕ} {u η a rate₀ : ℝ} {c : Design.Calendar N M η ε τ u}
    {dev : Desk i c.tests c.e c.level τ} {jobs : Pace.Counts c.tests}

/-- The apparatus uses the operating schedule in the common launch,
including finite-horizon precision, calibrated rates and the actual
terminal clock. There is no assumption comparing future values. -/
theorem implementation (hc : c.Runs jobs a rate₀ i dev)
    (K : Apparatus dev ν A H)
    (R : Live dev H → Option A → Other i ν (Live dev H))
    (T : ∀ j, (cycle (K.run.board R).terminal (K.run.board R).setup j).Alter)
    (h : (K.run.board R).Access T N) :
    let W := K.run.board R
    attacked (cycle W.terminal W.setup) T 1 (2*N) ≤ run W.terminal W.setup N ∧
    ∀ x, changed (cycle W.terminal W.setup) T (2*N) x →
      attacked (cycle W.terminal W.setup) T 1 (2*N) x < run W.terminal W.setup N x := by
  obtain ⟨_,_,_,_,_,_,_,hs,hr,hu⟩ := hc
  exact K.run.strict R T c.risk.finite hs hr hu h

end RenewableSelfRevision.ReadoutAudit
