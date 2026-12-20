import RenewableSelfRevision.ReadoutAudit.Meter
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

variable {H : Type}
namespace Meter
variable (M : Meter d ν A H) (x : Live d H)

def pass (y : Bool) : Option A → Bool → Z → Option (Live d H)
  | none => M.truth x
  | some a => M.after x y a

variable [Finite Z] [MeasurableSingletonClass Z]
def port : Port d ν (@ready i ε α τ n d H) A where
  sign := x.1.1
  proj := M.proj
  report b z := (M.selected x b z).signal
  read _ _ := (Set.toFinite _).measurableSet
  observe y := by
    refine ⟨M.marginal,?_⟩
    intro b z hz
    simp [selected,Desk.actual,hz]
  result := M.pass x
  known _ _ _ _ := (Set.toFinite _).measurableSet
  renew := by
    intro y z hz
    exact ⟨_,M.paid x y z hz,rfl⟩
  necessary _ b z _ := M.active x b z
  alternate := by
    intro y a
    refine ⟨M.turn x y a,M.release x y a,M.distinct x y a,?_⟩
    intro z _ h
    obtain ⟨u,hu,_⟩ := h
    exact M.engine x y a z u hu

variable (R : Live d H → Option A → Other i ν (Live d H))
def board : Board d ν (@ready i ε α τ n d H) A where
  port x := M.port x
  alternative := R

variable [Fintype H] [Fintype A]
theorem strict (T : ∀ j, (cycle (M.board R).terminal (M.board R).setup j).Alter)
    {N : ℕ} (ht : Horizon.small N ε) (hs : d.Socket)
    (hr : Horizon.rate i-ε ≤ d.top) (hu : d.top ≤ Horizon.rate i)
    (h : (M.board R).Access T N) :
    let W := M.board R
    attacked (cycle W.terminal W.setup) T 1 (2*N) ≤ run W.terminal W.setup N ∧
    ∀ x, changed (cycle W.terminal W.setup) T (2*N) x →
      attacked (cycle W.terminal W.setup) T 1 (2*N) x < run W.terminal W.setup N x :=
  (M.board R).dominance T ht hs hr hu h

end Meter
end RenewableSelfRevision.ReadoutAudit
