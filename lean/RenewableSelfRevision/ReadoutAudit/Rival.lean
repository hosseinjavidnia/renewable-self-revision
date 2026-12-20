import RenewableSelfRevision.ReadoutAudit.Rows
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

open RenewableSelfRevision.Hardware.Trial

/-- Under blind control a successful path needs a matching preselected
setting or a cold service or interference exception. The physical assay
program must survive its independent priced port. -/
def Rival (i : Plant) (ν : Measure Z) (Y : Set Z) :=
  (∃ (m e : Set Z), Y ⊆ m ∪ e ∧ ν.real m ≤ 1/2 ∧ ν.real e ≤ 0.01) ∨
  (∃ (P E C : Set Z), Y ⊆ (P ∩ C) ∪ E ∧ ν.real E ≤ interference i ∧
    ν.real P < 0.86 ∧ ν.real (P ∩ C) ≤ ν.real P * optimistic i)

/-- The random tape includes the draw for this early choice and all
subsequent reports and actions of its specified policy. -/
structure Other (i : Plant) (ν : Measure Z) (X : Type) where
  result : Z → Option X
  known : ∀ x, MeasurableSet {z | result z = some x}
  price : Rival i ν (win result (fun _ => true))

namespace Other
variable (o : Other i ν X)

def row (x : X) := ν.real {z | o.result z = some x}

theorem upper : (∑ x, o.row x) ≤ material i := by
  have he := whole (ν:=ν) Set.univ MeasurableSet.univ o.result o.known
  simp only [Set.univ_inter] at he
  unfold row
  rw [he]
  rcases o.price with ⟨m,e,h,hm,he'⟩|⟨P,E,C,h,h₁,h₂,h₃⟩
  · have hh := (measureReal_mono (μ:=ν) h).trans (measureReal_union_le ..)
    cases i <;>norm_num [material] <;>linarith
  have hc : material i = ceiling i := by cases i <;>rfl
  rw [hc]
  exact (port_upper i _ P E C h h₁ h₂ h₃).le

theorem limit (he : 0 < ε) : (∑ x, o.row x) ≤ Horizon.rate i+ε := by
  apply o.upper.trans
  cases i <;> norm_num [Horizon.rate,material]
  · linarith [paired.1,he]
  linarith [Exchange.exp10,he]

end Other
end RenewableSelfRevision.ReadoutAudit

