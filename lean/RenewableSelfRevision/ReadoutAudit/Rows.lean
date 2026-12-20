import RenewableSelfRevision.ReadoutAudit.Port
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

namespace Port
variable (p : Port d ν r A) (y : Bool)

def branch (b : Bool) (t : X → Bool) := p.seen y b ∩ win (p.result y none b) t

omit [Fintype X] in theorem expand (t : X → Bool) :
    p.denom y / 2 * p.score y none t =
      (ν.real (p.branch y y t)+ν.real (p.branch y (!y) t))/2 := by
  unfold score branch
  have hh := (p.pos y).ne'
  field_simp

omit [Fintype X] in theorem paid (hl : Horizon.rate i-ε ≤ d.top) :
    (Horizon.rate i-2*ε)/2 ≤ p.denom y / 2 * p.score y none r := by
  rw [expand]
  have hs : p.proj y ⁻¹' d.goal p.sign (d.allReport p.sign y) y ⊆ p.branch y y r :=
    subset_inter (d.lower_projection ν p.proj p.sign y (p.observe y)) (p.renew y)
  have he := measureReal_mono (μ:=ν) hs
  rw [(p.observe y).marginal] at he
  exact div_le_div_of_nonneg_right
    (((d.lower_rate y p.sign _ hl).trans he).trans (le_add_of_nonneg_right measureReal_nonneg))
    (by norm_num)

theorem measured_branch (b : Bool) :
    MeasurableSet (p.branch y b (fun _ => true)) :=
  (p.read b y).inter (measured _ (p.known y none b))

theorem ends (hu : d.top ≤ Horizon.rate i) (b : Bool) :
    ν.real (p.branch true b (fun _ => true))+ν.real (p.branch false b (fun _ => true))
      ≤ Horizon.rate i+ε := by
  have hd : Disjoint (p.branch true b (fun _ => true)) (p.branch false b (fun _ => true)) :=
    Set.disjoint_left.mpr fun _ h k => Ne.symm Bool.false_ne_true (Option.some.inj (h.1.symm.trans k.1))
  have hs : p.branch true b (fun _ => true) ∪ p.branch false b (fun _ => true) ⊆
      p.proj b ⁻¹' (d.matchRace b ∪ d.incident b) := by
    intro z hz
    rcases hz with hh|hh
    · exact p.necessary _ _ _ hh.1 hh.2
    exact p.necessary _ _ _ hh.1 hh.2
  rw [←measureReal_union hd (p.measured_branch false b)]
  apply (measureReal_mono hs).trans
  rw [(p.observe b).marginal]
  exact (measureReal_union_le ..).trans (add_le_add
    ((d.independent b).1.trans_le hu) (d.margin b))

theorem cap (hu : d.top ≤ Horizon.rate i) :
    (∑ y, p.denom y / 2 * p.score y none (fun _ => true)) ≤ Horizon.rate i + ε := by
  rw [Fintype.sum_bool,expand,expand]
  simp only [Bool.not_true,Bool.not_false]
  linarith [p.ends hu false,p.ends hu true]

omit [Fintype X] in theorem floor (hl : Horizon.rate i-ε ≤ d.top) :
    Horizon.rate i-2*ε ≤ ∑ y, p.denom y / 2 * p.score y none r := by
  rw [Fintype.sum_bool]
  linarith [p.paid false hl,p.paid true hl]

end Port
end RenewableSelfRevision.ReadoutAudit

