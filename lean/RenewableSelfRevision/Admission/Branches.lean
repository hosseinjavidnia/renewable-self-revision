import RenewableSelfRevision.Counting.Restart
import Mathlib.Probability.Kernel.Composition.Comp
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
namespace RenewableSelfRevision.Admission
variable {S X Y U : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]

/-- X includes the physical endpoint and its time. Only the finite mark
indexes the decision. A selected continuation can use the actual state
in its physical rates, with the remaining duration determined by that time. -/
def branch (o : X → Y) (ho : Measurable o) (k : Y → Kernel X S) : Kernel X S :=
  ⟨fun x => k (o x) x,
   (measurable_from_prod_countable_left (f := fun z : X × Y => k z.2 z.1)
     (fun y => (k y).measurable)).comp (measurable_id.prodMk ho)⟩

theorem partition (ν : Measure X) (o : X → Y) (ho : Measurable o) (k : Y → Kernel X S)
    {A : Set S} (ha : MeasurableSet A) :
    (branch o ho k ∘ₘ ν) A = ∑ y, ∫⁻ x in o ⁻¹' {y}, k y x A ∂ν := by
  have hs (y : Y) := ho (measurableSet_singleton y)
  let f := fun y : Y => (o ⁻¹' {y}).indicator (fun x => k y x A)
  have hf (y : Y) : Measurable (f y) := ((k y).measurable_coe ha).indicator (hs y)
  rw [Measure.bind_apply ha (branch o ho k).measurable.aemeasurable]
  have hw (x : X) : branch o ho k x A = ∑ y, f y x := by
    rw [Finset.sum_eq_single (o x)]
    · exact (Set.indicator_of_mem (show x ∈ o ⁻¹' {o x} from rfl) (fun u => k (o x) u A)).symm
    · intro y _ h
      exact Set.indicator_of_notMem (show x ∉ o ⁻¹' {y} from Ne.symm h) _
    · simp
  simp_rw [hw]
  rw [lintegral_finset_sum _ (fun y _ => hf y)]
  exact Finset.sum_congr rfl fun y _ => lintegral_indicator (hs y) _

theorem mass_cap (ν : Measure X) (o : X → Y) (ho : Measurable o) (k : Y → Kernel X S)
    (h : ∀ y x, k y x univ ≤ 1) :
    (branch o ho k ∘ₘ ν) univ ≤ ν univ := by
  rw [Measure.bind_apply MeasurableSet.univ (branch o ho k).measurable.aemeasurable]
  exact (lintegral_mono (g:=fun _ => 1) fun x => h (o x) x).trans_eq (by simp)

omit [Fintype Y] in
theorem timeout (ν : Measure X) (o : X → Y) (k : Y → Kernel X S) (y : Y)
    (h : ∀ x, o x = y → k y x univ = 1) (ho : Measurable o) :
    (∫⁻ x in o ⁻¹' {y}, k y x univ ∂ν) = ν (o ⁻¹' {y}) := by
  have hs := ho (measurableSet_singleton y)
  have he : ∀ᵐ x ∂ν.restrict (o ⁻¹' {y}), k y x univ = 1 :=
    (ae_restrict_mem hs).mono fun x hx => h x hx
  rw [lintegral_congr_ae (g:=fun _ => (1:ℝ≥0∞)) he]
  simp

/-- After evaluating at a cost by E, continue according to the test chosen
at each observation. The identity on timeouts and the specified fallback
on aborts are continuation laws in this same finite family. -/
theorem evaluation (ν : Measure U) (E : Kernel U X) (o : X → Y)
    (ho : Measurable o) (k : Y → Kernel X S) {A : Set S} (ha : MeasurableSet A) :
    ((branch o ho k ∘ₖ E) ∘ₘ ν) A = ∑ y, ∫⁻ x in o ⁻¹' {y}, k y x A ∂(E ∘ₘ ν) := by
  rw [← partition (E ∘ₘ ν) o ho k ha,Measure.bind_bind E.measurable.aemeasurable
    (branch o ho k).measurable.aemeasurable]
  rfl

end RenewableSelfRevision.Admission
