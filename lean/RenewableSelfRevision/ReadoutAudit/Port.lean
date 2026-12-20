import RenewableSelfRevision.ReadoutAudit.Slice
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

open Set MeasureTheory RenewableSelfRevision.Formation RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Recovery.Outcome
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ}
variable {X A Z : Type} [Fintype X] [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
variable {d : Desk i n ε α τ} {r : X → Bool}

/-- A prepared decision can lead to any physical successor. Absence of
service ends this survival branch. A surviving obstruction has an actual
successor with a false readiness flag. -/
structure Port (d : Desk i n ε α τ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (r : X → Bool) (A : Type) where
  sign : Bool
  proj : Bool → Z → d.Ω
  report : Bool → Z → Option Bool
  read : ∀ b y, MeasurableSet {z | report b z = some y}
  observe : ∀ y, d.Observation ν proj sign y (fun b => {z | report b z = some y})
  result : Bool → Option A → Bool → Z → Option X
  known : ∀ y a b x, MeasurableSet {z | result y a b z = some x}
  renew : ∀ y, proj y ⁻¹' d.goal sign (d.allReport sign y) y ⊆ win (result y none y) r
  necessary : ∀ y b z, report b z = some y → z ∈ win (result y none b) (fun _ => true) →
    proj b z ∈ d.matchRace b ∪ d.incident b
  alternate : ∀ y a, ∃ w p, ¬ Desk.agrees i y w p ∧
    ∀ z, report y z = some y → z ∈ win (result y (some a) y) (fun _ => true) →
      proj y z ∉ d.incident y → d.endpoint y w p (proj y z)

namespace Port
variable (p : Port d ν r A) (y : Bool)

def seen (b : Bool) := {z | p.report b z = some y}
def denom := ν.real (p.seen y y) + ν.real (p.seen y (!y))
def cell (a : Option A) (b : Bool) (x : X) :=
  ν.real (p.seen y b ∩ {z | p.result y a b z = some x})
def row (a : Option A) (x : X) := (p.cell y a y x+p.cell y a (!y) x)/p.denom y
def score (a : Option A) (t : X → Bool) :=
  let E := fun b => p.seen y b ∩ win (p.result y a b) t
  (ν.real (E y)+ν.real (E (!y)))/p.denom y

omit [Fintype X] in theorem pos : 0 < p.denom y := (d.denominator_bounds ν p.proj p.sign y (p.observe y)).1
omit [Fintype X] in theorem nonneg (a : Option A) (x : X) : 0 ≤ p.row y a x :=
  div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (p.pos y).le

theorem selected (a : Option A) (t : X → Bool) :
    ∑ x, p.row y a x * select t x = p.score y a t := by
  simp only [row,cell,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  rw [split (p.seen y y) (p.read y y) _ (p.known y a y), split (p.seen y (!y)) (p.read (!y) y) _ (p.known y a (!y))]
  rfl

theorem total (a : Option A) :
    ∑ x, p.row y a x = p.score y a (fun _ => true) := by
  simpa [select] using p.selected y a (fun _ => true)

theorem gap (hs : d.Socket) (a : A) :
    p.score y (some a) (fun _ => true) ≤ 1 ∧
    p.score y (some a) (fun _ => true) + 0.00022 < p.score y none r := by
  obtain ⟨w,q,hw,hq⟩ := p.alternate y a
  exact (d.conditional ν p.proj p.sign y w q hs (p.seen y)
    (fun b => win (p.result y (some a) b) (fun _ => true))
    (fun b => win (p.result y none b) r) (p.observe y)
    (fun b => measured _ (p.known y (some a) b)) hw
    (fun z hz => hq z hz.1 hz.2) (p.renew y)).2

end Port
end RenewableSelfRevision.ReadoutAudit

