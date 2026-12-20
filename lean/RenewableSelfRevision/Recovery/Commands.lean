import RenewableSelfRevision.Recovery.Survival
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
variable (s : Bool) (R : Bool → d.Ω → Path n)


def executable (i : Plant) (replace : Bool) :=
  i = .exchange → replace = false

def agrees (i : Plant) (y turn replace : Bool) :=
  turn = y ∧ (i = .catalyst → replace = y)

structure Socket : Prop where
  cold : i = .catalyst → d.lossRatio ≤ 0.001
  productive : i = .catalyst → 0.00035 ≤ d.socket false

theorem command (hs : d.Socket) (A E : Bool → Set d.Ω) (he : d.goal s R b ⊆ E b)
    {w p : Bool} (hr : ¬agrees i b w p)
    (hu : d.Allowed s R b w p A) :
    d.score s R b A ≤ 1 ∧ d.score s R b A + 0.00022 < d.score s R b E := by
  refine ⟨d.unit _ _ _ _,?_⟩
  have hh := d.guard b s R E he
  by_cases hw : w = b
  · have hn := _root_.not_imp.mp (show ¬(i = .catalyst → p = b) from fun h => hr ⟨hw,h⟩)
    have hc := hn.1
    have hl := hs.cold hc
    cases b
    · have hp : p = true := Bool.eq_true_of_not_eq_false hn.2
      subst p
      linarith [(d.pulse s R hc (hs.productive hc) hl A E he w hu).1]
    have hp : p = false := Bool.eq_false_iff.mpr hn.2
    subst p
    have ho := d.no_tip s R hc hl w A hu
    subst i
    dsimp at hh
    linarith
  have hv := d.wrong_write b s R A hu hw
  cases i <;>norm_num [Hardware.Decision.maxOther] at hv hh <;>linarith

theorem lower_rate (hh : Horizon.rate i-ε ≤ d.top) :
    Horizon.rate i-2*ε ≤ d.μ.real (d.goal s R b) :=
  le_trans (by linarith : Horizon.rate i-2*ε ≤ d.top-ε) (d.paid b s R).1

theorem upper_rate (hh : d.top ≤ Horizon.rate i)
    (E : Set d.Ω) (h : E ⊆ {w | point i (d.run s R b w)}) :
    d.μ.real E ≤ Horizon.rate i+ε := by
  have hs : E ⊆ d.matchRace b ∪ d.incident b := by
    intro w hw
    refine or_iff_not_imp_right.mpr fun hn => ?_
    have he := (wiring i (d.run s R b w)).mandatory (h hw)
    rw [run,d.intact _ _ _ hn] at he
    change d.best b w ∨ false = true at he
    exact he.resolve_right Bool.false_ne_true
  have hg := (measureReal_mono (μ:=d.μ) hs).trans (measureReal_union_le ..)
  rw [(d.independent b).1] at hg
  exact hg.trans (add_le_add hh (d.margin b))

end Desk
end Tape
end RenewableSelfRevision.Recovery
