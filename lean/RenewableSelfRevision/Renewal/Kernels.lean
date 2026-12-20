import Mathlib.Probability.Kernel.Composition.MeasureComp
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-!
Ordered return kernels on arbitrary measurable spaces. All guards
and tags are part of the one-step kernels. No discrete-state, atomic,
independent, or lower-bounded transition assumption is made for support.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal
variable {S : Type} [MeasurableSpace S]

/-- Endpoints reached with positive transition probability to a target. -/
def pre (K : Kernel S S) (A : Set S) : Set S := {x | 0 < K x A}

theorem measurable_pre (K : Kernel S S) {A : Set S} (hA : MeasurableSet A) :
    MeasurableSet (pre K A) :=
  measurableSet_lt measurable_const (K.measurable_coe hA)

theorem one_step_pos (μ : Measure S) (K : Kernel S S) {A : Set S} (hA : MeasurableSet A) :
    0 < (K ∘ₘ μ) A ↔ 0 < μ (pre K A) := by
  have he : Function.support (fun x => K x A) = pre K A := by
    ext x
    exact (Function.mem_support.trans pos_iff_ne_zero.symm)
  rw [Measure.bind_apply hA K.measurable.aemeasurable,
      lintegral_pos_iff_support (K.measurable_coe hA), he]

/-- Unnormalised forward propagation in chronological order. -/
def advance : List (Kernel S S) → Measure S → Measure S
  | [], μ => μ
  | K :: rest, μ => advance rest (K ∘ₘ μ)

/-- Backward propagation of positive-probability capability. -/
def canFinish : List (Kernel S S) → Set S → Set S
  | [], A => A
  | K :: rest, A => pre K (canFinish rest A)

theorem measurable_canFinish (plan : List (Kernel S S)) {A : Set S}
    (hA : MeasurableSet A) : MeasurableSet (canFinish plan A) := by
  induction plan with
  | nil => exact hA
  | cons K _ ih => exact measurable_pre K ih

/-- Includes conditional activation, paid refills and phase-dependent deadlines.
The final set can require both restored apparatus and a stocked inlet. -/
theorem advance_pos (plan : List (Kernel S S)) (μ : Measure S) {A : Set S}
    (hA : MeasurableSet A) :
    0 < advance plan μ A ↔ 0 < μ (canFinish plan A) := by
  induction plan generalizing μ with
  | nil => exact Iff.rfl
  | cons K rest ih =>
    rw [advance, ih, canFinish]
    exact one_step_pos μ K (measurable_canFinish rest hA)

/-- Endpoint allowed by a predecessor kernel and then exercised under a fresh
challenge. Even without any point atoms, the required test is exact. -/
theorem later_change_pos (μ : Measure S) (K : Kernel S S) {R A : Set S}
    (hR : MeasurableSet R) (hA : MeasurableSet A) :
    0 < (K ∘ₘ μ.restrict R) A ↔ 0 < μ (R ∩ pre K A) := by
  rw [one_step_pos (μ.restrict R) K hA, Measure.restrict_apply' hR, Set.inter_comm]

theorem one_step_lower (μ : Measure S) (K : Kernel S S) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {p : ℝ≥0∞}
    (hp : ∀ x ∈ A, p ≤ K x B) :
    p * μ A ≤ (K ∘ₘ μ) B := by
  rw [Measure.bind_apply hB K.measurable.aemeasurable, ← lintegral_indicator_const hA p]
  exact lintegral_mono (Set.indicator_le hp)

/-- Conditional lower bounds on the covered set propagate without restoring
a missing mass or resetting an endpoint. -/
theorem advance_lower (plan : List (Kernel S S)) (μ : Measure S) {A : Set S}
    (hA : MeasurableSet A) {p : ℝ≥0∞}
    (hp : ∀ K ∈ plan, ∀ x ∈ A, p ≤ K x A) :
    p ^ plan.length * μ A ≤ advance plan μ A := by
  induction plan generalizing μ with
  | nil => simp only [List.length_nil, pow_zero, one_mul, advance, le_refl]
  | cons K rest ih =>
    have h1 := one_step_lower μ K hA hA (hp K List.mem_cons_self)
    have h2 := ih (K ∘ₘ μ) (fun k hk => hp k (List.mem_cons_of_mem _ hk))
    rw [List.length_cons, pow_succ, mul_assoc, advance]
    exact (mul_le_mul' le_rfl h1).trans h2

theorem advance_upper (plan : List (Kernel S S)) (μ : Measure S) {d : ℝ≥0∞}
    (hd : ∀ K ∈ plan, ∀ x, K x Set.univ ≤ d) :
    advance plan μ Set.univ ≤ d ^ plan.length * μ Set.univ := by
  induction plan generalizing μ with
  | nil => simp only [List.length_nil, pow_zero, one_mul, advance, le_refl]
  | cons K rest ih =>
    have h1 : (K ∘ₘ μ) Set.univ ≤ d * μ Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable, ← lintegral_const]
      exact lintegral_mono (hd K List.mem_cons_self)
    have h2 := ih (K ∘ₘ μ) (fun k hk => hd k (List.mem_cons_of_mem _ hk))
    rw [List.length_cons, pow_succ, mul_assoc, advance]
    exact h2.trans (mul_le_mul' le_rfl h1)

end RenewableSelfRevision.Renewal
