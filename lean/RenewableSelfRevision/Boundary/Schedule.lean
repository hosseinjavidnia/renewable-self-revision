import RenewableSelfRevision.Boundary.Ledger
import RenewableSelfRevision.Renewal.Cuts

/-! Schedules filter the program list on *all* physically possible branches.
A successful functional change counts as a material reversal only after a
separate test of the incumbent, successor and the actual transfer. -/
noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Renewal Ledger
open scoped Classical

structure Schedule (I Ω C : Type*) where
  capacity : I → ℝ
  initial : Ω → I → ℝ
  deadline : Ω → ℝ
  word : Ω → List (Move I)
  possible : C → Set Ω
  physics : Ω → List (Move I) → Prop

namespace Schedule
variable {I Ω C : Type*} (B : Schedule I Ω C)

def affordable (x : Ω) :=
  legal B.capacity (B.initial x) (B.word x) ∧ duration (B.word x) ≤ B.deadline x ∧
  ∀ r, List.IsPrefix r (B.word x) → B.physics x r

def implements (c : C) := ∀ x ∈ B.possible c, B.affordable x

def funded (D : Menu C) {c : C} (hc : c ∈ D.allowed) (ha : B.implements c) : Menu C :=
  ⟨D.allowed.filter B.implements, c,Finset.mem_filter.mpr ⟨hc,ha⟩⟩

theorem branches {D : Menu C} {c : C} (hc : c ∈ D.allowed) (ha : B.implements c)
    {p : C} (hp : p ∈ (B.funded D hc ha).allowed) {x : Ω} (hx : x ∈ B.possible p)
    {r : List (Move I)} (hr : List.IsPrefix r (B.word x)) :
    legal B.capacity (B.initial x) r ∧ valid B.capacity (stock (B.initial x) r) ∧
    duration r ≤ B.deadline x ∧ B.physics x r := by
  obtain ⟨hl,ht,hf⟩ := (Finset.mem_filter.mp hp).2 x hx
  obtain ⟨h₁,h₂,h₃⟩ := prefix_bound _ _ _ hl ht hr
  exact ⟨h₁,h₂,h₃,hf r hr⟩

end Schedule

structure Handoff (T : Type) (Ω : Type*) where
  old : Ω → Finset T
  fresh : Ω → Finset T
  before : Ω → Finset T → Set ℝ
  after : Ω → Finset T → Set ℝ
  constructed : Set Ω
  different : Set Ω
  supported : Set Ω

namespace Handoff
variable {T : Type} {Ω : Type*} [MeasurableSpace Ω] (H : Handoff T Ω)

def reversal (x : Ω) :=
  disabling (H.before x) (H.old x) ∧ 0 < capability (H.before x (H.fresh x)) ∧
  disabling (H.after x) (H.fresh x) ∧ 0 < capability (H.after x (H.old x))

def actual (E : Events Ω) := E.turn ∩ H.constructed ∩ H.different ∩ H.supported ∩ {x | H.reversal x}

theorem cuts {E : Events Ω} {x : Ω} (hx : x ∈ H.actual E) :
    (∃ o ⊆ H.old x, isCut (H.before x) o) ∧ (∃ i ⊆ H.fresh x, isCut (H.after x) i) ∧
    ¬disabling (H.before x) (H.fresh x) ∧ ¬disabling (H.after x) (H.old x) ∧
    H.old x ≠ H.fresh x := by
  obtain ⟨ho,hi,hn,hu⟩ := hx.2
  refine ⟨cut_exists ho,cut_exists hn,fun h => hi.ne' h.2,fun h => hu.ne' h.2,?_⟩
  intro he
  rw [←he] at hi
  exact hi.ne' ho.2

def tests (x : Ω) :=
  x ∈ H.constructed ∧ x ∈ H.different ∧ x ∈ H.supported ∧ H.reversal x

theorem recognized {E : Events Ω} {μ : Bool → Measure Ω}
    (ht : ∀ e, ∀ᵐ x ∂μ e, x ∈ E.turn → H.tests x) :
    fair μ (H.actual E) = fair μ E.turn := by
  have he (e) : (μ e).real (H.actual E) = (μ e).real E.turn := by
    refine measureReal_congr ?_
    filter_upwards [ht e] with x hx
    apply propext
    refine ⟨fun h => h.1.1.1.1,fun h => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx h
    exact ⟨⟨⟨⟨h,h₁⟩,h₂⟩,h₃⟩,h₄⟩
  rw [fair,he,he,fair]

end Handoff

namespace Experiment
variable {I A O M Ω : Type*} [MeasurableSpace Ω] [Fintype O]
    (P : Experiment A O Ω) (ν : Bool → Measure Ω) [∀ e, IsProbabilityMeasure (ν e)]
    (n : ℕ) (E : Events Ω) (B : Schedule I Ω (Table A O M)) (c : Table A O M)
    {D : Menu (Table A O M)} (hc : c ∈ D.allowed) (ha : B.implements c)

theorem comparison {F : Floors} {b : Bool → ℝ} {β U : ℝ} {N : Menu (Table A O M)}
    (ht : ∀ e, Trial F E (P.outcome ν n c e) (b e)) (hb : β ≤ (b true+b false)/2)
    (hN : ∀ t ∈ N.allowed, fair (P.outcome ν n t) E.service ≤ U)
    (hs : U < F.floor β) :
    P.reliabilityPair ν n E N < F.floor β ∧
    F.floor β ≤ P.reliabilityPair ν n E (B.funded D hc ha) :=
  ⟨(N.upper hN).trans_lt hs,
   le_trans (Events.sufficient ht hb)
    ((B.funded D hc ha).available (fun r => fair (P.outcome ν n r) E.service) (Finset.mem_filter.mpr ⟨hc,ha⟩))⟩

include ha in
theorem physical {T : Type} (H : Handoff T Ω) {F : Floors} {b q : Bool → ℝ}
    (ht : ∀ e, Trial F E (P.outcome ν n c e) (b e))
    (hq : ∀ e, (P.outcome ν n c e).real E.live * q e ≤
      (P.outcome ν n c e).real (E.live ∩ E.opposite))
    (hs : ∀ e, ∀ᵐ x ∂P.outcome ν n c e, x ∈ B.possible c)
    (hk : ∀ x ∈ B.possible c, B.affordable x → x ∈ E.turn → H.tests x) :
    F.live/2 * (max 0 (F.p*F.h+q true-1)+max 0 (F.p*F.h+q false-1)) ≤
      fair (P.outcome ν n c) (H.actual E) := by
  rw [H.recognized]
  · exact Events.paired_changes ht hq
  intro e
  filter_upwards [hs e] with x hx using hk x hx (ha x hx)

end Experiment
end RenewableSelfRevision.Boundary
