import RenewableSelfRevision.Recovery.Stations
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

def halt := ⋃ g, {w | ¬d.ok b g w}
def unavailable := {w | b = true ∧ ¬d.spare b w}
def incident := d.halt b ∪ wrong (d.assay b) b ∪ unavailable d b ∪
    {w | ¬(Gauge.positive d.offset (d.slopes b w) ↔ b = true)} ∪
    {w | ¬(accepts (d.train b w) ↔ b = true)} ∪
    {w | ¬(cleared (d.evidence b w) ↔ b = true)} ∪
    {w | ¬∀ j, d.receipt b j w}

theorem sick : d.μ.real (d.halt b) ≤ 13 * (ε/32) := by
  apply (measureReal_iUnion_fintype_le _).trans
  refine (Finset.sum_le_sum (fun g _ => d.absent b g)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Guard = 13 by decide]
  simp

theorem failure : d.μ.real (unavailable d b) ≤ ε/8 := by
  cases b
  · have hh := d.small.1
    simp [unavailable];positivity
  exact (measureReal_mono (fun _ hw => hw.2)).trans d.staged

theorem margin : d.μ.real (d.incident b) ≤ ε := by
  unfold incident
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) (d.readings b)).trans
  apply (add_le_add (add_le_add (measureReal_union_le _ _) (d.fresh_test b)) le_rfl).trans
  have hh := (measureReal_union_le (μ:=d.μ) (d.halt b ∪ wrong (d.assay b) b) (unavailable d b)).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (d.sick b) (d.raw b))) (failure d b))
  have hg := (measureReal_union_le (μ:=d.μ)
    (d.halt b ∪ wrong (d.assay b) b ∪ unavailable d b)
    {w | ¬(Gauge.positive d.offset (d.slopes b w) ↔ b = true)}).trans (add_le_add hh (d.sight b))
  linarith [d.private_fit b,d.small.1]

def frame (w : d.Ω) : Frame n where
  comparator := d.assay b w
  read := d.ok b monitor w
  completed := d.ok b supply w
  grace := d.ok b stage w
  present := d.spare b w
  alive := d.ok b live w

theorem clean {w : d.Ω} (h : w ∉ d.incident b) :
    (∀ g, d.ok b g w) ∧ strobe i (d.frame b w) = some b ∧
    (Gauge.positive d.offset (d.slopes b w) ↔ b = true) ∧
    (accepts (d.train b w) ↔ b = true) ∧ (cleared (d.evidence b w) ↔ b = true) ∧
    ∀ j, d.receipt b j w := by
  simp only [incident,halt,unavailable,wrong,mem_union,mem_setOf_eq,not_or,not_not,
    mem_iUnion,not_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨hg,hr⟩,hs⟩,hj⟩,ha⟩,hv⟩,hm⟩ := h
  refine ⟨hg,?_,hj,ha,hv,hm⟩
  have hh : ready (d.frame b w) := ⟨hg _,hg _,hg _⟩
  cases b
  · exact (certificate i _).2.1.mpr ⟨hg _,fun hh => Bool.false_ne_true (hr.mp hh.2.1)⟩
  exact (certificate i _).1.mpr ⟨hg _,hh,hr.mpr rfl,fun _ => not_not.mp fun ht => hs ⟨rfl,ht⟩⟩

end Desk
end Tape
end RenewableSelfRevision.Recovery
