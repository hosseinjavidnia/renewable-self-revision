import RenewableSelfRevision.Inspection.Hardware

/-! Calibration paths with fresh inputs after each paid rejection.
The latent matching bit is used to carve out a smaller path event.
At an actual acceptance the data, not this bit, license the record.
Additional appointment and old-duty losses may depend on the data. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


variable {Z : Type*} [MeasurableSpace Z] {d}
structure Frames (d : Desk i n ε α τ) (Z : Type*) [MeasurableSpace Z] where
  ν : Measure Z
  prob : IsProbabilityMeasure ν
  start : Set Z
  first : MeasurableSet start
  matched : ℕ → Z → Bool
  trial : ℕ → Z → d.Ω
  sensor : ∀ j, Measurable (trial j)
  input : ∀ j, Measurable (matched j)

namespace Frames
attribute [instance] prob
variable (F : Frames d Z)

def frame (j : ℕ) (b : Bool) (A : Set d.Ω) := {w | F.matched j w = b ∧ F.trial j w ∈ A}

def queue : ℕ → Set Z
  | 0 => F.start
  | n+1 => queue n ∩ F.frame n false d.refused

def acceptAt (j : ℕ) := F.queue j ∩ F.frame j true (Initial.clearedRoute i d)
def qualified : ℕ → Set Z
  | 0 => ∅
  | n+1 => qualified n ∪ F.acceptAt n

def Fresh (k : ℕ) := ∀ j < k, ∀ b A, F.ν.real (F.queue j ∩ F.frame j b A) =
  F.ν.real (F.queue j) * d.μ.real A / 2

theorem read (j : ℕ) (b : Bool) (A : Set d.Ω) : MeasurableSet (F.frame j b A) :=
  ((F.input j) (measurableSet_singleton _)).inter ((F.sensor j) (d.legal_event A))

theorem test (k : ℕ) : MeasurableSet (F.queue k) := by
  induction k with
  | zero => exact F.first
  | succ k ih => exact ih.inter (F.read _ _ _)

theorem split (k : ℕ) : Disjoint (F.qualified k) (F.queue k) := by
  induction k with
  | zero => simp [qualified]
  | succ k ih =>
    rw [qualified,queue,disjoint_union_left]
    refine ⟨ih.mono_right inter_subset_left,Set.disjoint_left.mpr ?_⟩
    intro w hq h
    exact Bool.false_ne_true (h.2.1.symm.trans hq.2.1)

theorem data {k : ℕ} {w : Z} (h : w ∈ F.qualified k) :
    ∃ j < k, F.matched j w = true ∧ F.trial j w ∈ Initial.clearedRoute i d ∧
      (∀ l < j, F.matched l w = false ∧ ¬accepts (d.train false (F.trial l w))) := by
  have hp : ∀ m, w ∈ F.queue m → ∀ l < m, F.matched l w = false ∧
      ¬accepts (d.train false (F.trial l w)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm l hl
      rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with he|he
      · subst l;exact hm.2
      exact ih hm.1 l he
  induction k with
  | zero => exact False.elim h
  | succ k ih =>
    rcases h with h | h
    · obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j,hj.trans (Nat.lt_succ_self _),h⟩
    exact ⟨k,Nat.lt_succ_self _,h.2.1,h.2.2,hp k h.1⟩

theorem mass (k : ℕ) (hf : F.Fresh k) :
    F.ν.real (F.queue k) ≤ (0.5:ℝ)^k ∧
    0.9999 * F.ν.real F.start ≤ F.ν.real (F.qualified k) + 0.9999 * F.ν.real (F.queue k) := by
  induction k with
  | zero => simp [queue,qualified,measureReal_le_one]
  | succ k ih =>
    have hi0 := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hp : 0 ≤ F.ν.real (F.queue k) := measureReal_nonneg
    have hu : d.μ.real d.refused ≤ 1 := measureReal_le_one
    have hh := F.split k
    have hs : Disjoint (F.qualified k) (F.acceptAt k) := hh.mono_right inter_subset_left
    rw [qualified,measureReal_union hs ((F.test k).inter (F.read _ _ _)),queue,acceptAt,hf k (Nat.lt_succ_self _),hf k (Nat.lt_succ_self _)]
    rw [pow_succ]
    have he := d.small.2
    have hi := mul_le_mul_of_nonneg_left (Initial.route i d) hp
    have hj := mul_le_mul_of_nonneg_left d.rejected hp
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu hp]
    linarith [mul_le_mul_of_nonneg_left he hp]

/-- At each index the initial eligible pool is restricted before sampling
fresh trials. The outage is only charged on the same initial path law. -/
theorem launch {k : ℕ} (hf : F.Fresh k) (hk : (0.51:ℝ)^k < 0.001)
    (ready outage : Set Z) (hs : 0.998 ≤ F.ν.real F.start)
    (hl : F.ν.real outage ≤ 0.001)
    (h : F.qualified k \ outage ⊆ ready) : 0.995 < F.ν.real ready := by
  have ht : F.qualified k ⊆ ready ∪ outage := fun z hz =>
    or_iff_not_imp_right.mpr (fun hn => h ⟨hz,hn⟩)
  have he := (measureReal_mono (μ:=F.ν) ht).trans (measureReal_union_le ..)
  have hh := (F.mass k hf).1.trans_lt
    ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num : (0.5:ℝ) ≤ 0.51) k).trans_lt hk)
  linarith [(F.mass k hf).2]
end Frames

end RenewableSelfRevision.Recovery.Tape.Desk

