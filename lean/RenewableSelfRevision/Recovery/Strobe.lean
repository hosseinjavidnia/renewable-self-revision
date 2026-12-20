import RenewableSelfRevision.Recovery.Samples
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

structure Frame (n : ℕ) where
  comparator : Fin n → Pairing
  read : Bool
  completed : Bool
  grace : Bool
  present : Bool
  alive : Bool

def ready (z : Frame n) :=
  z.read = true ∧ z.completed = true ∧ z.grace = true

def sent (i : Plant) (z : Frame n) :=
  ready z ∧ report z.comparator ∧ (i = .catalyst → z.present = true)
def strobe (i : Plant) (z : Frame n) : Option Bool :=
  if z.alive then some (decide (sent i z)) else none

theorem certificate (i : Plant) (z : Frame n) :
    (strobe i z = some true ↔ z.alive ∧ sent i z) ∧
    (strobe i z = some false ↔ z.alive ∧ ¬sent i z) ∧
    (strobe i z = none ↔ z.alive = false) := by
  cases h : z.alive <;>simp [strobe,h]

theorem silent (i : Plant) (z : Frame n) (hl : z.alive) (ht : ¬ready z) :
    strobe i z = some false := (certificate i z).2.1.mpr ⟨hl,fun hh => ht hh.1⟩

theorem high (i : Plant) (z : Frame n) (ht : 0 < τ) (ha : 0 < α)
    (hn : diagnostic τ α ≤ n) (T : Assay μ F) (ω : Ω)
    (hb : ∀ j < n, T.beta j ω ≤ 1/256)
    (h : strobe i z = some true)
    (hh : ready z → ∀ j < n, T.keep j ω = 1)
    (hw : ready z → (∑ j, (count (z.comparator j):ℝ)) = rawScore T.toTrials n ω) :
    1/α ≤ formula τ n (T.total n ω)/2 ∧ (i = .catalyst → z.present) := by
  obtain ⟨_,hr,hs,hh'⟩ := (certificate i z).1.mp h
  refine ⟨(certified T ht ha hn ω hb ⟨hh hr,?_⟩).2,hh'⟩
  rw [←hw hr]
  unfold report at hs
  have he := Int.cast_le (R:=ℝ) |>.mpr hs
  push_cast at he
  linarith

variable (f : Ω → Frame n) (w : Ω → Fin n → Pairing)

def missed (i : Plant) (b : Bool) : Set Ω := {ω | strobe i (f ω) ≠ some b}
def switchError : Set Ω := {ω | (f ω).comparator ≠ w ω}
def wrong (b : Bool) : Set Ω := {ω | ¬ (report (w ω) ↔ b = true)}
def failure : Set Ω := {ω | ¬ ((f ω).alive ∧ ready (f ω))}
def contact (i : Plant) (b : Bool) : Set Ω :=
  {ω | i = .catalyst ∧ b = true ∧ (f ω).present = false}

theorem partition (i : Plant) (b : Bool) :
    missed f i b ⊆ wrong w b ∪ failure f ∪ switchError f w ∪ contact f i b := by
  intro ω h
  by_contra hv
  simp only [wrong,failure,switchError,contact,mem_union,mem_setOf_eq,not_or,
    not_not,ne_eq] at hv
  obtain ⟨⟨⟨ha,hl,hr⟩,he⟩,hc⟩ := hv
  apply h
  cases b
  · apply (certificate i _).2.1.mpr
    exact ⟨hl,fun hs => Bool.false_ne_true (ha.mp (he ▸ hs.2.1))⟩
  refine (certificate i _).1.mpr ⟨hl,hr,?_,?_⟩
  · rw [he];exact ha.mpr rfl
  intro hi
  cases hh : (f ω).present
  · exact (hc ⟨hi,rfl,hh⟩).elim
  rfl

variable [IsProbabilityMeasure μ]

theorem charged {b : Bool} (hr : μ.real (wrong w b) ≤ ε/8)
    (hf : μ.real (failure f) ≤ ε/4)
    (hs : μ.real (switchError f w) ≤ ε/8)
    (ht : μ.real (contact f i b) ≤ ε/8) : μ.real (missed f i b) ≤ 5*ε/8 := by
  apply (measureReal_mono (partition f w i b)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) ht).trans
  linarith [measureReal_union_le (μ:=μ) (wrong w b) (failure f)]

end RenewableSelfRevision.Recovery
