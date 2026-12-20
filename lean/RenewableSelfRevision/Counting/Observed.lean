import RenewableSelfRevision.Counting.Finite
import RenewableSelfRevision.Counting.Marked

/-! Join the finite survival graph to the actual return events. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {k : Kernel S S} {X : ℕ → Ω → S} {alive : ℕ → Set Ω}
open Matrix Renewal
variable [Fintype S] [MeasurableSingletonClass S] {M : Matrix S S ℝ} {u : S → ℝ}
omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem finish_mass (n : ℕ) :
    finish u (M ^ n) = mass u M n := by
  have he (m : ℕ) (i : S) : ∑ j, (M ^ m) i j = tailWeight M m i := by
    induction m generalizing i with
    | zero => simp [tailWeight,Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ',tailWeight]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,ih]
  unfold finish mass
  simp only [vecMul,dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,he]

structure Observed (μ : Measure Ω) (X : ℕ → Ω → S) (alive : ℕ → Set Ω)
    (k : Kernel S S) (M : Matrix S S ℝ) (u : S → ℝ) : Prop where
  start : Restart μ (fun _ => k) X alive
  nn : ∀ i j, 0 ≤ M i j
  cap : ∀ i, ∑ j, M i j ≤ 1
  atom : ∀ i j, k i {j} = ENNReal.ofReal (M i j)
  pos : ∀ i, 0 ≤ u i
  init : ∀ i, μ.map (X 0) {i} = ENNReal.ofReal (u i)

namespace Observed
variable (h : Observed μ X alive k M u)
include h

theorem finite (n : ℕ) : μ (alive n) = ENNReal.ofReal (mass u M n) := by
  rw [h.start.probability,finite_product h.nn h.pos h.atom h.init,finish_mass]

theorem limit [IsFiniteMeasure μ] :
    μ (⋂ n, alive n) = ENNReal.ofReal (∑ i, u i * survival M i) := by
  have ht := h.start.forever
  simp_rw [← h.start.probability, h.finite] at ht
  exact tendsto_nhds_unique ht (ENNReal.tendsto_ofReal (mass_limit u h.nn h.cap))

theorem positive [IsFiniteMeasure μ] :
    0 < μ (⋂ n, alive n) ↔
      ∃ C : Set S, Class M C ∧ ∃ x ∈ C, reached u M x := by
  rw [h.limit,ENNReal.ofReal_pos,positive_class h.pos h.nn h.cap]

theorem unit [IsProbabilityMeasure μ] : ∑ i, u i = 1 := by
  have hu := h.finite 0
  simp [h.start.start,mass,tailWeight] at hu
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => h.pos i)] using
    congrArg ENNReal.toReal hu.symm

theorem sure [IsProbabilityMeasure μ] :
    μ (⋂ n, alive n) = 1 ↔ ∀ i, reached u M i → ∑ j, M i j = 1 := by
  rw [h.limit, ← sure_iff h.pos h.unit h.nn h.cap]
  constructor
  · intro hu
    have hn := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
      mul_nonneg (h.pos i) (survival_nonneg h.nn h.cap i)
    simpa [ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal hu
  · intro hu
    rw [hu,ENNReal.ofReal_one]

end Observed
end RenewableSelfRevision.Counting
