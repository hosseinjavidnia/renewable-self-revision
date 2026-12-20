import RenewableSelfRevision.Recovery.Operate
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
open ProbabilityTheory

theorem separate {J : Type} [Fintype J] (D : J → Slot) {j l : J} (h : j ≠ l)
    (E : Set (D j).S) (F : Set (D l).S) :
    (sequence D).real ({w | w j ∈ E} ∩ {w | w l ∈ F}) =
    (D j).prob.real E * (D l).prob.real F := by
  have hh := iIndepFun_pi (μ:=fun x => (D x).prob)
    (X:=fun x => id (α:=(D x).S)) (fun _ => measurable_id.aemeasurable)
  have he := (hh.indepFun h).measure_inter_preimage_eq_mul E F trivial trivial
  rw [←law D j E,←law D l F]
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)

abbrev matchRace := {w | d.best b w}
abbrev other (w : d.Ω) : Bool := w (b,.setting)
abbrev cold (w : d.Ω) : Bool := w (b,.tip)
abbrev off := d.matchRace b ∩ {w | d.other b w}
abbrev filled := {w | d.spare b w}
abbrev low := {w | d.cold b w}
abbrev top := i.compulsory*d.final

theorem independent :
    d.μ.real (d.matchRace b) = d.top ∧
    d.μ.real (d.filled b) = d.socket b ∧ d.μ.real (d.low b) = d.lossRatio ∧
    d.μ.real (d.off b) = d.top*auxiliary i ∧
    d.μ.real (d.filled b ∩ d.matchRace b) = d.socket b*d.top ∧
    d.μ.real (d.filled b ∩ d.low b) = d.socket b*d.lossRatio := by
  have hu := chance (terminal_ok d.final_ok).2
  have hl := chance d.registered
  have hs := chance (d.socket_ok b)
  refine ⟨(law d.book (b,.race) {x | x = true}).trans hu,
    (law d.book (b,.contact) {x | x = true}).trans hs,
    (law d.book (b,.tip) {x | x = true}).trans hl,?_,?_,?_⟩
  · exact (separate d.book (j:=(b,.race)) (l:=(b,.setting)) (by simp)
      {x | x = true} {x | x = true}).trans (congrArg₂ (·*·) hu (chance (aux_ok i)))
  · exact (separate d.book (j:=(b,.contact)) (l:=(b,.race)) (by simp)
      {x | x = true} {x | x = true}).trans (congrArg₂ (·*·) hs hu)
  exact (separate d.book (j:=(b,.contact)) (l:=(b,.tip)) (by simp)
    {x | x = true} {x | x = true}).trans (congrArg₂ (·*·) hs hl)

theorem legal_event (E : Set d.Ω) : MeasurableSet E := (Set.toFinite E).measurableSet

theorem lower (i : Plant) : 0.81 < i.ideal := by
  cases i <;>norm_num [Plant.ideal,lottery.1];linarith [paired.1]

def wrongCap : Plant → ℝ
  | .catalyst => 0.737
  | .exchange => 0.05

theorem detent : d.μ.real (d.off b) ≤ wrongCap i := by
  rw [(d.independent b).2.2.2.1]
  refine (mul_le_mul_of_nonneg_right (terminal_ok d.final_ok).1.2 (aux_ok i).1).trans ?_
  cases i <;>simp only [auxiliary,Plant.compulsory,wrongCap,lottery.1,lottery.2]
  · have hh : 0 < race 5 := by linarith [(race_bounds (j:=5) (by norm_num)).1]
    rw [mul_assoc,mul_div_cancel₀ _ hh.ne']
    exact paired.2.2.1.le
  norm_num

end Desk
end Tape
end RenewableSelfRevision.Recovery
