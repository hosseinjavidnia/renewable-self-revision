import RenewableSelfRevision.Recovery.Theorem
import RenewableSelfRevision.Recovery.Episodes
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]

def select (r : X → Bool) : X → ℝ := fun x => if r x then 1 else 0
def win (f : Z → Option X) (r : X → Bool) := {z | ∃ x, f z = some x ∧ r x}

theorem split (E : Set Z) (hE : MeasurableSet E) (f : Z → Option X)
    (hf : ∀ x, MeasurableSet {z | f z = some x}) (r : X → Bool) :
    ∑ x, ν.real (E ∩ {z | f z = some x}) * select r x = ν.real (E ∩ win f r) := by
  let G := fun x => if r x then E ∩ {z | f z = some x} else ∅
  have hh : Pairwise (Function.onFun Disjoint G) := by
    intro x y he
    apply Set.disjoint_left.mpr
    intro z h k
    simp [G] at h k
    exact he (Option.some.inj (h.2.2.symm.trans k.2.2))
  have hu : (⋃ x, G x) = E ∩ win f r := by
    ext z
    simp [G,win];grind
  have hm : ∀ x, MeasurableSet (G x) := by
    intro x
    unfold G
    split
    · exact hE.inter (hf x)
    exact MeasurableSet.empty
  rw [← hu,measureReal_iUnion_fintype hh hm]
  exact Finset.sum_congr rfl fun x _ => by cases hx : r x <;>simp [G,select,hx]

theorem whole (E : Set Z) (hE : MeasurableSet E) (f : Z → Option X)
    (hf : ∀ x, MeasurableSet {z | f z = some x}) :
    ∑ x, ν.real (E ∩ {z | f z = some x}) = ν.real (E ∩ win f (fun _ => true)) := by
  simpa [select] using split (ν:=ν) E hE f hf (fun _ => true)

theorem measured (f : Z → Option X)
    (hf : ∀ x, MeasurableSet {z | f z = some x}) : MeasurableSet (win f (fun _ => true)) := by
  have he : win f (fun _ => true) = ⋃ x, {z | f z = some x} := by ext;simp [win]
  rw [he]
  exact MeasurableSet.iUnion hf

end RenewableSelfRevision.ReadoutAudit

