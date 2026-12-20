import RenewableSelfRevision.Recovery.Register
import RenewableSelfRevision.Ensemble.Readmission
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
open Outcome
namespace Desk
variable (d : Desk i n ε α τ)

def references (e : ℚ) (v : (Fin n → Pairing) × (Fin n → Bool) × (Fin n → Gauge.Test)) :=
  accepts v.1 ∧ cleared v.2.1 ∧ Gauge.positive e v.2.2
/-- Fixed true coordinates and polarity are carried across the life of
the apparatus. Only signed, observed trial data live in this record. -/
abbrev Cache := Bool × {v // references (n:=n) d.offset v}
def login (s : Bool) {w : d.Ω} (h : w ∈ Initial.clearedRoute i d) : d.Cache :=
  ⟨s,⟨⟨d.train true w,d.evidence true w,d.slopes true w⟩,h.1,h.2.1,h.2.2.1⟩⟩

variable (f : ℝ) (hf : 0 < f)
def record (s : d.Cache) : Record :=
  ⟨s.1,f,2*Gauge.reading d.offset s.2.1.2.2,hf,
    by linarith [show 0.02 < Gauge.reading d.offset s.2.1.2.2 from s.2.2.2.2]⟩

variable (R : d.Cache → Bool → d.Ω → Path n)

def update (s : d.Cache) (b : Bool) (w : d.Ω) : d.Cache :=
  if b then if h : w ∈ Initial.clearedRoute i d then d.login (!s.1) h else s else s

theorem inherited (s : d.Cache) (b : Bool) (w : d.Ω)
    (h : w ∈ d.goal s.1 (R s) b) :
    d.record f hf (d.update s b w) =
    d.next (d.record f hf s) (R s) b h := by
  cases b
  · simp [update,next]
  have hw := d.fresh_rank (d.record f hf s) (R s) h
  simp only [update,if_true,dif_pos hw,next]
  rfl

def check (s : d.Cache) (b : Bool) : Hardware.Lane.Row i d.μ Unit where
  ideal := d.matchRace b
  paid := d.goal s.1 (R s) b
  lost := fun _ => d.incident b
  share := fun _ => ε
  start := (d.supported b).1
  retain := by
    intro w hw
    by_cases hn : w ∈ d.incident b
    · exact Or.inr (mem_iUnion.mpr ⟨(),hn⟩)
    have he : (d.run s.1 (R s) b w).raceWon := by
      rw [run,d.intact _ _ _ hn];exact hw
    exact Or.inl (capture _ he (d.stable b s.1 _ hn).2)
  cost := fun _ => d.margin b
  total := by simp;linarith [d.small.2]

def delivered (s : d.Cache) (b : Bool) :=
  {w | point i (d.run s.1 (R s) b w)}

theorem service (s : d.Cache) (b : Bool) :
    d.goal s.1 (R s) b ⊆ d.delivered R s b ∧ d.μ.real (d.delivered R s b) ≤ i.upper := by
  refine ⟨fun _ h => h.2.2.2.2.1,?_⟩
  apply i.final_ceiling _ (d.matchRace b) (d.incident b) _ (d.supported b).2
    ((d.margin b).trans (by linarith [d.small.2]))
  intro w hw
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have he := (wiring i (d.run s.1 (R s) b w)).mandatory hw
  rw [run,d.intact _ _ _ hn] at he
  change d.best b w ∨ false = true at he
  exact he.resolve_right Bool.false_ne_true

def admission : Ensemble.Readmission d.Cache d.Ω i.lower i.upper where
  law := fun _ _ => d.μ
  prob := fun _ _ => inferInstance
  restore := fun s b => d.goal s.1 (R s) b
  change := fun s => d.goal s.1 (R s) true
  endAt := fun s b t => {w | d.update s b w = t}
  unique := by
    intro s b t u h
    exact Set.disjoint_left.mpr fun _ ht hu => h (Eq.trans (Eq.symm ht) hu)
  covers := fun s b _ _ => mem_iUnion.mpr ⟨_,rfl⟩
  marked := fun _ => Subset.refl _
  measured := fun _ _ _ => d.legal_event _
  measuredR := fun _ _ => d.legal_event _
  measuredJ := fun _ => d.legal_event _
  lower := fun s b => (Hardware.Lane.row i (d.check R s b)).1.le
  upper := fun s b => (measureReal_mono (d.service R s b).1).trans (d.service R s b).2
  turn := fun s => (Hardware.Lane.row i (d.check R s true)).1.le

end Desk
end Tape
end RenewableSelfRevision.Recovery
