import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Positivity

/-! No iid assumption. The analyst conditions on a past containing
the previous service flags and realized uses. This past does not have
to be observable by the controller. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Count
open Finset MeasureTheory
open scoped Classical

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

structure History (Ω : Type*) [m₀ : MeasurableSpace Ω] where
  service : ℕ → Set Ω
  uses : ℕ → Ω → ℕ
  history : ℕ → MeasurableSpace Ω
  included : ∀ i, history i ≤ m₀
  knows : ∀ i j, j < i → MeasurableSet[history i] (service j)
  recorded : ∀ i j, j < i → Measurable[history i] (uses j)

namespace History
variable (H : History Ω) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B z : ℝ} {n k : ℕ}

def run (n : ℕ) := {w | ∀ i < n, w ∈ H.service i}
def count (n : ℕ) (w : Ω) := ∑ i ∈ range n, H.uses i w
def joint (n k : ℕ) := {w | w ∈ H.run n ∧ H.count n w ≤ k}
def test (z : ℝ) (i : ℕ) := (H.service i).indicator (fun w => z ^ H.uses i w)
def weight (z : ℝ) (n : ℕ) := (H.run n).indicator (fun w => z ^ H.count n w)

theorem run_known (n : ℕ) : MeasurableSet[H.history n] (H.run n) := by
  simp only [run,Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter (H.knows n i)

theorem count_known (n : ℕ) : Measurable[H.history n] (H.count n) :=
  Finset.measurable_sum _ fun i hi => H.recorded n i (mem_range.mp hi)

theorem joint_measurable (n k : ℕ) : MeasurableSet (H.joint n k) :=
  H.included n _ ((H.run_known n).inter
    ((H.count_known n) (Set.to_countable (Set.Iic k)).measurableSet))

theorem test_known (z : ℝ) (i : ℕ) : Measurable (H.test z i) :=
  (Measurable.indicator
    ((measurable_of_countable (fun k : ℕ => z^k)).comp (H.recorded (i+1) i (by omega)))
    (H.knows (i+1) i (by omega))).mono (H.included _) le_rfl

theorem known (z : ℝ) (n : ℕ) : Measurable[H.history n] (H.weight z n) :=
  ((measurable_of_countable (fun k : ℕ => z^k)).comp (H.count_known n)).indicator (H.run_known n)

theorem nonneg (hz : 0 ≤ z) (n : ℕ) (w : Ω) : 0 ≤ H.weight z n w := by
  unfold weight Set.indicator
  split <;> positivity

theorem integrable (hz : 0 ≤ z) (hu : z ≤ 1) (n : ℕ) : Integrable (H.weight z n) μ := by
  refine Integrable.of_bound ((H.known z n).mono (H.included _) le_rfl).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (H.nonneg hz n w)]
    unfold weight Set.indicator
    split
    · exact pow_le_one₀ hz hu
    exact zero_le_one

theorem test_integrable (hz : 0 ≤ z) (hu : z ≤ 1) (i : ℕ) : Integrable (H.test z i) μ := by
  refine Integrable.of_bound (H.test_known z i).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun w => by
    unfold test Set.indicator
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
      exact pow_le_one₀ hz hu
    simp

theorem step (z : ℝ) (n : ℕ) :
    H.weight z (n+1) = H.weight z n * H.test z n := by
  funext w
  have he : w ∈ H.run (n+1) ↔ w ∈ H.run n ∧ w ∈ H.service n := by
    simp [run,Nat.forall_lt_succ_right]
  simp only [weight,test,Set.indicator,he,Pi.mul_apply,count,sum_range_succ,pow_add]
  split_ifs <;> simp_all

theorem iterative (hz : 0 < z) (hu : z ≤ 1) (hb : 0 ≤ B)
    (h : ∀ i, ∀ᵐ w ∂μ, w ∈ H.run i → μ[H.test z i|H.history i] w ≤ B) (n : ℕ) :
    (∫ w, H.weight z n w ∂μ) ≤ B^n := by
  induction n with
  | zero => simp [weight,run,count]
  | succ i ih =>
    rw [pow_succ,←integral_condExp (H.included i)]
    refine le_trans (b:=(∫ w, H.weight z i w ∂μ) * B) ?_
      (mul_le_mul_of_nonneg_right ih hb)
    rw [←integral_mul_const,H.step z i]
    have hi := H.integrable (μ:=μ) hz.le hu (i+1)
    rw [step] at hi
    have he := condExp_mul_of_stronglyMeasurable_left
      (H.known z i).stronglyMeasurable hi (H.test_integrable hz.le hu _)
    refine integral_mono_ae integrable_condExp ((H.integrable hz.le hu _).mul_const _) ?_
    filter_upwards [h i,he] with w hw he'
    rw [he',Pi.mul_apply]
    by_cases hm : w ∈ H.run i
    · exact mul_le_mul_of_nonneg_left (hw hm) (H.nonneg hz.le _ _)
    simp [weight,hm]

theorem low_count (hz : 0 < z) (hu : z ≤ 1) (hb : 0 ≤ B)
    (h : ∀ i, ∀ᵐ w ∂μ, w ∈ H.run i → μ[H.test z i|H.history i] w ≤ B) (n k : ℕ) :
    μ.real (H.joint n k) ≤ (z^k)⁻¹ * B^n := by
  rw [le_inv_mul_iff₀ (pow_pos hz _)]
  have he : ∫ w, (H.joint n k).indicator (fun _ => z^k) w ∂μ = z^k * μ.real (H.joint n k) := by
    rw [integral_indicator (H.joint_measurable _ _),setIntegral_const,smul_eq_mul,mul_comm]
  rw [←he]
  refine le_trans (integral_mono ((integrable_const _).indicator (H.joint_measurable _ _))
    (H.integrable hz.le hu n) ?_) (H.iterative hz hu hb h n)
  intro w
  by_cases hw : w ∈ H.joint n k
  · rw [Set.indicator_of_mem hw,weight,Set.indicator_of_mem hw.1]
    exact pow_le_pow_of_le_one hz.le hu hw.2
  rw [Set.indicator_of_notMem hw]
  exact H.nonneg hz.le n w

theorem price (B : ℝ → ℝ) (hb : ∀ z ∈ Set.Ioc (0:ℝ) 1, 0 ≤ B z)
    (h : ∀ z ∈ Set.Ioc (0:ℝ) 1, ∀ i, ∀ᵐ w ∂μ,
      w ∈ H.run i → μ[H.test z i|H.history i] w ≤ B z) (n k : ℕ) :
    μ.real (H.joint n k) ≤ ⨅ z : Set.Ioc (0:ℝ) 1, (z.val^k)⁻¹ * (B z.val)^n := by
  haveI : Nonempty (Set.Ioc (0:ℝ) 1) := ⟨⟨1,one_pos,le_rfl⟩⟩
  exact le_ciInf fun z => H.low_count z.property.1 z.property.2 (hb _ z.property)
    (h _ z.property) n k

end History
end RenewableSelfRevision.Boundary.Count
