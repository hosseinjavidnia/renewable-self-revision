import RenewableSelfRevision.Inspection.Blind

/-! Operational projection versus actual first return. Chronology,
the deadline, and inherited eligibility cannot be recovered from a sign
or from a live service outcome alone. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


def standard (b : Bool) : d.Link b d.Ω where
  ν := d.μ
  prob := inferInstance
  proj := id
  measured := measurable_id
  marginal := fun _ => rfl
  omission := ∅
  visible := MeasurableSet.empty
  expense := by simpa using d.small.1.le
  index := b
  fixed := rfl

theorem standard_traced (s : Bool) (R : Bool → d.Ω → Path n) :
    (d.standard b).Traced s (d.run s R b) := by
  have he : ∀ w ∈ (d.standard b).clean, d.run s R b w = d.nominal b s w :=
    fun w hw => d.intact b s (R b) ((d.standard b).no_incident hw)
  constructor
  · intro w hw;rw [he w hw];rfl
  · intro w hw;rw [he w hw];exact ⟨rfl,rfl,Bool.false_ne_true⟩
  · intro w hw;rw [he w hw];rfl
  · intro w hw _;rw [he w hw];rfl
  · intro w hw hb hi
    have hl := (d.clean b (w:=w) ((d.standard b).no_incident hw)).2.1
    have hc : d.spare b w := ((certificate _ _).1.mp (hl.trans (congrArg some hb))).2.2.2 hi
    rw [he w hw]
    change d.ok b mount w = (d.spare b w && d.ok b mount w)
    simp [hc]
  · intro w hw;rw [he w hw];rfl
  · intro w hw _;rw [he w hw];exact ⟨rfl,rfl,rfl⟩
  · intro w hw _ _;rw [he w hw];exact ⟨rfl,rfl,rfl⟩

theorem standard_ticket : (d.standard b).ticket = d.strict b := by
  ext w
  simp [Link.ticket,Link.clean,Link.bad,standard,strict,and_comm]

variable {Z : Type*} {H : Type} [MeasurableSpace Z] [MeasurableSpace H] {d b}
namespace Link
variable (L : d.Link b Z) (x : Z → Path n) (E : Set H)

/-- The indexing is over all event boundaries. `ready` refers to
the entire ready set before testing eligibility or the requested mark.
The initial state must be the pending state. -/
structure Journal (Z H : Type*) where
  ready : Z → ℕ → Prop
  endAt : Z → ℕ → H
  cost : Z → ℕ → ℝ
  active : Z → ℕ → Prop
  tagged : Z → ℕ → Prop

def returned (j : Journal Z H) (D : ℝ) (A : Set H) :=
  {z | ∃ k, (∀ l < k, ¬j.ready z l) ∧ j.ready z k ∧ j.active z k ∧
    j.cost z k ≤ D ∧ j.tagged z k ∧ j.endAt z k ∈ A}

omit [MeasurableSpace Z] [MeasurableSpace H] in
theorem first_only (j : Journal Z H) (D : ℝ) {k : ℕ} {z : Z}
    (h : j.ready z k) (hf : ∀ l < k, ¬j.ready z l) :
    z ∈ returned j D E ↔ j.active z k ∧ j.cost z k ≤ D ∧
      j.tagged z k ∧ j.endAt z k ∈ E := by
  refine ⟨?_,fun he => ⟨k,hf,h,he⟩⟩
  rintro ⟨l,hl,hr,he⟩
  have hx : l = k := le_antisymm (le_of_not_gt fun hu => hl _ hu h)
    (le_of_not_gt fun hu => hf _ hu hr)
  exact hx ▸ he

/-- At the scheduled release boundary check the actual state once,
before moving to the fresh draw. An earlier untagged return vetoes
use of the later one. `ends` is a physical interface, including paid
inlet or an explicit pre-load convention. -/
structure Records (s : Bool) (j : Journal Z H) (D : ℝ) : Prop where
  traced : L.Traced s x
  ends : ∀ z ∈ L.clean, completed i (outcome i (x z)) →
    ∃ k, (∀ l < k, ¬j.ready z l) ∧ j.ready z k ∧ j.active z k ∧
      j.cost z k ≤ D ∧ j.tagged z k ∧ j.endAt z k ∈ E
  service : returned j D univ ⊆ {z | point i (x z)}

namespace Records
variable {L x E} {s : Bool} {j : Journal Z H} {D : ℝ}
    (h : L.Records x E s j D)
include h

omit [MeasurableSpace H] in
theorem eligible : L.ticket ⊆ returned j D E := fun z hz =>
  h.ends z hz.1 (h.traced.complete hz)

omit [MeasurableSpace H] in
theorem order : i.strong < L.ν.real (returned j D E) ∧
    L.ν.real (returned j D E) ≤ L.ν.real {z | point i (x z)} ∧
    L.ν.real {z | point i (x z)} ≤ i.upper := by
  refine ⟨L.ticket_strong.trans_le (measureReal_mono h.eligible),measureReal_mono ?_,
    h.traced.survivor.2⟩
  rintro z ⟨k,hf,hr,ha,ht,hm,_⟩
  exact h.service ⟨k,hf,hr,ha,ht,hm,trivial⟩

end Records
end Link

open Link in
theorem history_return (E : Set H) (hE : MeasurableSet E)
    (ν : Measure H) (K : Bool → Kernel H H)
    (L : ∀ b, H → d.Link b Z) (x : Bool → H → Z → Path n)
    (s : H → Bool) (j : Bool → H → Journal Z H) (D : ℝ)
    (h : ∀ b u, u ∈ E → (L b u).Records (x b u) E (s u) (j b u) D)
    (hk : ∀ b u, u ∈ E → K b u E = (L b u).ν (returned (j b u) D E))
    (w : List Bool) :
    ν E * (ENNReal.ofReal i.strong)^w.length ≤ Renewal.advance (w.map K) ν E := by
  rw [mul_comm,←List.length_map (f:=K)]
  apply Renewal.advance_lower _ ν hE
  intro k hv u hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
  rw [hk v u hu]
  exact (ENNReal.ofReal_le_ofReal (h v u hu).order.1.le).trans ENNReal.ofReal_toReal_le

end RenewableSelfRevision.Recovery.Tape.Desk

