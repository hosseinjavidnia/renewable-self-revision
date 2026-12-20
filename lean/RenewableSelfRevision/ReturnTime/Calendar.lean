import RenewableSelfRevision.ReturnTime.Unique
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
variable {S : Type*} [Countable S] {P : Chain S} {h : Mass S}

def product (K L : Rows S) (i : S) := send (K i) L

omit [Countable S] in
theorem action (K L : Rows S) (p : Mass S) :
    send (send p K) L = send p (product K L) := by
  ext j
  simp only [send,product,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]

/-- X is a conservative transition semigroup, with exponential
observation law ν. The observation rule is treated separately. -/
structure Calendar (S : Type*) where
  ν : Measure ℝ≥0
  law : IsProbabilityMeasure ν
  X : ℝ≥0 → Rows S
  rows : ∀ t i, ∑' j, X t i j = 1
  seen : ∀ i j, Measurable (fun t => X t i j)
  move : ∀ s t, product (X s) (X t) = X (s+t)

namespace Calendar
variable (C : Calendar S)

def observed : Rows S := fun i j => ∫⁻ t, C.X t i j ∂C.ν

theorem total (i : S) : ∑' j, C.observed i j = 1 := by
  haveI := C.law
  unfold observed
  rw [←lintegral_tsum (f:=fun j t => C.X t i j) (fun j => (C.seen i j).aemeasurable)]
  simp [C.rows,lintegral_const]

theorem commute (s : ℝ≥0) : product (C.X s) C.observed = product C.observed (C.X s) := by
  ext i j
  have hh t : (∑' k, C.X s i k*C.X t k j) = ∑' k, C.X t i k*C.X s k j := by
    change product (C.X s) (C.X t) i j = product (C.X t) (C.X s) i j
    rw [C.move,C.move,add_comm]
  unfold product send observed
  simp_rw [←lintegral_const_mul _ (C.seen _ _),←lintegral_mul_const _ (C.seen _ _)]
  rw [←lintegral_tsum (f:=fun k t => C.X s i k*C.X t k j)
        (fun k => (measurable_const.mul (C.seen k j)).aemeasurable),
      ←lintegral_tsum (f:=fun k t => C.X t i k*C.X s k j)
        (fun k => ((C.seen i k).mul measurable_const).aemeasurable)]
  simp_rw [hh]

theorem mixture (p : Mass S) (j : S) :
    send p C.observed j = ∫⁻ t, send p (C.X t) j ∂C.ν := by
  simp only [send,observed]
  rw [lintegral_tsum (f:=fun i t => p i*C.X t i j)
    (fun i => (measurable_const.mul (C.seen i j)).aemeasurable)]
  exact tsum_congr fun i => (lintegral_const_mul _ (C.seen i j)).symm

theorem fixed {p : Mass S} (hc : ∀ t, send p (C.X t) = p) :
    send p C.observed = p := by
  haveI := C.law
  ext i
  rw [C.mixture]
  simp [hc,lintegral_const]

theorem stationary_iff {p : Mass S} (hp : ∑' i, p i = 1)
    (hpos : ∀ i j, 0 < C.observed i j) :
    (∀ t, send p (C.X t) = p) ↔ send p C.observed = p := by
  refine ⟨C.fixed, fun he t =>
    unique C.total hpos ((mass (C.rows t) p).trans hp) hp ?_ he⟩
  rw [action,C.commute,←action,he]

theorem law_of_time (D : Drift P h) (o : S) (he : C.observed = sample P h) :
    (∑' i, stationary P h o i) = 1 ∧
    (∀ i, 0 < stationary P h o i) ∧
    (∀ t, send (stationary P h o) (C.X t) = stationary P h o) ∧
    ∀ q : Mass S, (∑' i, q i) = 1 → (∀ t, send q (C.X t) = q) → q = stationary P h o := by
  have hp : ∀ i j, 0 < C.observed i j := he.symm ▸ full D
  have hu : send (stationary P h o) C.observed = stationary P h o := by
    rw [he]
    exact invariant D o (he ▸ C.total)
  exact ⟨unit D o,positive D o,(C.stationary_iff (unit D o) hp).mpr hu,
    fun _ hq hs => unique C.total hp hq (unit D o) (C.fixed hs) hu⟩

end Calendar
end RenewableSelfRevision.ReturnTime
