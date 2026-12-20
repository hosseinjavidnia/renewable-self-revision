import RenewableSelfRevision.Recovery.History
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape

structure Slot where
  S : Type
  outcomes : Fintype S
  p : S → ℝ
  law : @Law S outcomes p
attribute [instance] Slot.outcomes

namespace Slot
variable (d : Slot)
instance : MeasurableSpace d.S := ⊤
instance : MeasurableSingletonClass d.S := ⟨fun _ => trivial⟩

def prob := Measure.sum fun x => ENNReal.ofReal (d.p x) • Measure.dirac x

theorem formula (E : Set d.S) :
    d.prob E = ∑ x, if x ∈ E then ENNReal.ofReal (d.p x) else 0 := by
  rw [prob,Measure.sum_apply_of_countable,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∈ E <;>simp [Measure.smul_apply,Measure.dirac_apply',
    Set.indicator,h]

instance : IsProbabilityMeasure d.prob := by
  refine ⟨?_⟩
  simp only [formula,mem_univ,if_true]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => d.law.nn i),d.law.sum,ENNReal.ofReal_one]

theorem freq (E : Set d.S) :
    d.prob.real E = ∑ x, if x ∈ E then d.p x else 0 := by
  rw [measureReal_def,formula,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    split <;>simp [ENNReal.toReal_ofReal (d.law.nn x)]
  intro x _
  split <;> simp
end Slot

variable {J : Type} [Fintype J] (D : J → Slot)
abbrev Draw := ∀ j, (D j).S
def sequence : Measure (Draw D) := Measure.pi (fun j => (D j).prob)
instance : IsProbabilityMeasure (sequence D) := by unfold sequence;infer_instance

theorem law (j : J) (E : Set (D j).S) :
    (sequence D).real {ω | ω j ∈ E} = (D j).prob.real E :=
  (measurePreserving_eval (fun j => (D j).prob) j).measureReal_preimage
    (show MeasurableSet E from trivial).nullMeasurableSet

theorem misses (j : J) (E : Set (D j).S)
    (h : 1-ε ≤ (D j).prob.real E) :
    (sequence D).real {ω | ω j ∉ E} ≤ ε := by
  change (sequence D).real {ω | ω j ∈ Eᶜ} ≤ ε
  rw [law D j Eᶜ, measureReal_compl (show MeasurableSet E from trivial)]
  simp
  linarith

end Tape
end RenewableSelfRevision.Recovery
