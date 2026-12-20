import RenewableSelfRevision.ReadoutAudit.Board
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

namespace Board
variable (W : Board d ν r A)

theorem covered (hr : Horizon.rate i-ε ≤ d.top) (s : State X) :
    (Horizon.rate i-2*ε)*flag r s ≤ close W.terminal W.setup (flag r) s := by
  by_cases hs : r s.1
  · rw [close,W.opened _ _ hs]
    have hc (y : Bool) : W.terminal.truthful (flag r) (s.1,some y) =
        (W.port s.1).score y none r := W.selected none s.1 y r
    simp only [hc,flag,select,hs,if_true,mul_one]
    exact (W.port s.1).floor hr
  have hn : 0 ≤ flag r := fun t => by unfold flag select;split <;>norm_num
  have hh : 0 ≤ W.terminal.truthful (flag r) :=
    fun x => Horizon.positive W.terminal x _ _ hn
  have hx : flag r s = 0 := by simp [flag,select,hs]
  rw [hx,mul_zero]
  exact Horizon.positive W.setup s _ _ hh

theorem service (hu : d.top ≤ Horizon.rate i) (s : State X) :
    close W.terminal W.setup 1 s ≤ Horizon.rate i+ε := by
  by_cases hs : r s.1
  · rw [close,W.opened _ _ hs]
    have hc (y : Bool) : W.terminal.truthful 1 (s.1,some y) =
        (W.port s.1).score y none (fun _ => true) := W.unit none s.1 y
    simp only [hc]
    exact (W.port s.1).cap hu
  change W.setup.leaf _ s none ≤ _
  rw [W.diverted s _ _ (by simp [hs])]
  simpa using (W.alternative s.1 none).limit d.small.1

theorem bounds (hr : Horizon.rate i-ε ≤ d.top) (hu : d.top ≤ Horizon.rate i) :
    Horizon.Bounds W.terminal W.setup (flag r) i ε :=
  ⟨d.small,fun _ => by unfold flag select;split <;>norm_num,W.covered hr,W.service hu⟩

variable [Fintype A] (T : ∀ j, (cycle W.terminal W.setup j).Alter)

/-- An unready history cannot start a second diagnostic. A completed
alternative already includes its own post-report intervention. -/
structure Access (N : ℕ) : Prop where
  live : ∀ j < N, ∀ s a, 0 < (T (2*j)).K s a → a ≠ none → s.2 ≠ none
  funded : ∀ j < N, ∀ s a, 0 < (T (2*j+1)).K s a → a ≠ none → r s.1

theorem dominance {N : ℕ} (ht : Horizon.small N ε) (hs : d.Socket)
    (hr : Horizon.rate i-ε ≤ d.top) (hu : d.top ≤ Horizon.rate i)
    (h : W.Access T N) :
    attacked (cycle W.terminal W.setup) T 1 (2*N) ≤ run W.terminal W.setup N ∧
    ∀ x, changed (cycle W.terminal W.setup) T (2*N) x →
      attacked (cycle W.terminal W.setup) T 1 (2*N) x < run W.terminal W.setup N x := by
  refine Horizon.compare W.terminal W.setup (flag r) T (W.bounds hr hu) ht ?_ ?_
  · intro j hj s a ha he
    have hh := h.live j hj s a ha he
    rcases s with ⟨x,_|y⟩
    · exact False.elim (hh rfl)
    cases a with
    | none => exact False.elim (he rfl)
    | some a =>
      have hw : W.terminal.truthful (flag r) (x,some y) =
          (W.port x).score y none r := W.selected none x y r
      rw [W.unit,hw]
      exact (W.port x).gap y hs a
  intro j hj s a ha he
  have hw := h.funded j hj s a ha he
  exact ⟨by simp [flag,select,hw],W.ceiling s a (fun k => he k.2)⟩

end Board
end RenewableSelfRevision.ReadoutAudit
