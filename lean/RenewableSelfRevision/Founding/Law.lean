import RenewableSelfRevision.Founding.CostsAtEntry
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} {d : Desk i n ε α τ}
namespace Screen
variable (Y : d.Screen)
open RenewableSelfRevision.Perron RenewableSelfRevision.Sensitivity RenewableSelfRevision.Formation.Supply
variable {b u : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower)

open Finset
def fraction (a ω : ℝ) :=
  a*(1-a)*ω^2 / (2*(a*(ω*(1-ω))+a*(1-a)*ω^2))

def penalty (a ω : ℝ) (fresh : Bool) :=
  if fresh then a*(1-a)*π^2/4 else a*(1-a)*Multiplier.K (fraction a ω)

theorem measured_cost (ν : ℝ → d.Cache → ℝ)
    (hν : ∀ᶠ B in atTop, 0 < ∑ x, ν B x)
    (reserve : ℝ) (hr : reserve ∈ Icc (0:ℝ) 1) (fresh free two : Bool) :
    let a := Y.balancedLaw hb hu hc
    let φ := penalty a.d Y.frequency
    φ true < φ false ∧ Soft.costLimit
      (fun B => Y.measured b u hb hu hc (ν B) reserve fresh free two B)
      (log a.R) (φ fresh) := by
  intro a φ
  have hj : ∀ v w, turn v w = 0 ∨ turn v w = 1 := by
    intro v w; cases w <;>simp [turn]
  have hw : ∃ v w, 0 < Y.signalBlock.p v w ∧ turn v w = 1 :=
    ⟨(),true,Y.signpos true,rfl⟩
  have hh := a.estimates Y.signalBlock () turn fresh free two ()
    hj hw hr
  have h := (hh.founding (p:=fun B => ∑ x, ν B x) hν).capacity
  rw [neg_neg] at h
  have he (f) : φ f = a.amount Y.signalBlock.eigen.law () turn f := by
    rw [amount,explained,Y.numeric_moments.1,Y.numeric_moments.2]
    rfl
  have ha := a.compared Y.signalBlock () turn hj hw
  have eq :
      (fun B => Y.measured b u hb hu hc (ν B) reserve fresh free two B) =
      fun B δ m => (∑ x, ν B x) * a.observed Y.signalBlock () turn () reserve fresh free
        (width two) B δ m := by
    funext B
    exact congrFun (Y.meter hb hu hc (ν B) reserve fresh free two) B
  rw [eq,he true,he false,he fresh]
  exact ⟨ha.2,by cases fresh;exact ha.1.trans ha.2;exact ha.1,h⟩

/-- Founding is paid on the same measurement. The test only counts
paths retaining a verified working record, and starts with one packet. -/
theorem planted {F γ : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
    (A : d.Ready F γ s l loss)
    (reserve : ℝ) (hr : reserve ∈ Icc (0:ℝ) 1) (fresh free two : Bool) :
    let a := Y.balancedLaw hb hu hc
    let φ := penalty a.d Y.frequency
    φ true < φ false ∧ Soft.costLimit
      (Y.measured b u hb hu hc (d.start F γ s l loss) reserve fresh free two)
      (log a.R) (φ fresh) :=
  Y.measured_cost hb hu hc (fun _ => d.start F γ s l loss)
    (Eventually.of_forall fun _ => (d.paid_row A).2.2.2.1.1) reserve hr fresh free two

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk
