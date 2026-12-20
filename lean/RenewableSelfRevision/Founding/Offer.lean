import RenewableSelfRevision.Founding.Signal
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
def placed (fresh y e : Bool) : ℝ := if e && (!fresh || y) then 1 else 0

/-- On an actual charge, integrate a fresh packet and the fair relative
orientation, and pass the retained record. Paid trials do not have an
independent probability of success attached to a chosen mark. -/
def yieldAt (b u : ℝ) (x : d.Cache) (act f : Bool)
    (V : d.Cache → Bool → ℝ) : ℝ :=
  if f then
    if act then
      u * (∑ e : Bool, d.pay (Y.take e) (fun w => V (d.update x e w) e)) / 2
    else u*b*V x false
  else (1-u)*b*V x false

theorem powered_sum (x : d.Cache) (act f y : Bool) (V : Bool → ℝ) :
    let a := Y.balancedLaw hb hu hc
    a.coin y * Y.yieldAt b u x act f (fun _ => V) =
      ∑ e, a.probability Y.signalBlock () act (f,y,e) * V (act && f && e) := by
  intro a
  cases f
  · have hh (e : Bool) : a.probability Y.signalBlock () act (false,y,e) =
        a.a*a.coin y*Y.signalBlock.eigen.q () e := by
      simpa [Supply.probability,Supply.missed] using a.passive Y.signalBlock () e y
    simp only [hh,Bool.and_false,Bool.false_and,←sum_mul,←mul_sum,
      Block.Eigen.q_total,yieldAt,if_false,Bool.false_eq_true]
    change _ = (1-u)*b*_ * 1 * _
    ring
  cases act
  · have hh (e : Bool) : a.probability Y.signalBlock () false (true,y,e) =
        u*b*a.coin y*Y.signalBlock.eigen.q () e := rfl
    simp only [hh,Bool.false_and,←sum_mul,←mul_sum,Block.Eigen.q_total,yieldAt,
      if_false,Bool.false_eq_true,if_true]
    ring
  have hh (e : Bool) : a.probability Y.signalBlock () true (true,y,e) =
      u*a.coin y*Y.signed e := by
    simpa [Supply.probability,Supply.missed] using a.deployed Y.signalBlock Y.signal_price () e y
  simp only [yieldAt,if_true,hh,fixed,Bool.true_and,Fintype.sum_bool,signed]
  ring

def assess (b u : ℝ) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hc : b < i.lower)
    (B reserve r : ℝ) (fresh : Bool) (V : d.Cache → ℝ → ℝ → ℝ) (x : d.Cache)
    (k z : ℝ) (act : Bool) :=
  ∑ f : Bool, ∑ y : Bool, if reserve ≤ k - flag (act && f) then
      (Y.balancedLaw hb hu hc).coin y * Y.yieldAt b u x act f (fun j e =>
        V j (min B (k-flag (act && f)+flag y)) (z+(placed fresh y e-r)))
    else 0

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk

