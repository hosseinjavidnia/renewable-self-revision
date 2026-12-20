import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Common adaptive experiments can retain arbitrary measurable records.
No state outside the record is available to the policy. -/
noncomputable section
namespace RenewableSelfRevision.Matched
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {S T H A O : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace H]
  [MeasurableSpace A] [MeasurableSpace O]

structure Experiment (H A O : Type*) [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace O] where
  command : Kernel H A
  finite : IsSFiniteKernel command
  update : (H × A) × O → H
  measured : Measurable update

attribute [instance] Experiment.finite

abbrev Plant (S A O : Type*) [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace O] :=
  Kernel (S × A) (S × O)

variable (P : Plant S A O) (Q : Plant T A O) (e : Experiment H A O)

def value (f : S × H → ℝ≥0∞) (x : S × H) :=
  ∫⁻ a, ∫⁻ y, f (y.1,e.update ((x.2,a),y.2)) ∂P (x.1,a) ∂e.command x.2

@[fun_prop] theorem value_measurable [IsSFiniteKernel P] {f : S × H → ℝ≥0∞} (hf : Measurable f) :
    Measurable (value P e f) := by
  let k : Kernel (S × H) A := e.command.comap (Prod.snd : S × H → H) measurable_snd
  let g : (S × H) × A → S × A := fun y => (y.1.1,y.2)
  let r : Kernel ((S × H) × A) (S × O) := P.comap g (by unfold g; fun_prop)
  let F : ((S × H) × A) × (S × O) → ℝ≥0∞ :=
    fun z => f (z.2.1,e.update ((z.1.1.2,z.1.2),z.2.2))
  have hm : Measurable F := hf.comp (measurable_snd.fst.prodMk (e.measured.comp (by fun_prop)))
  exact (hm.lintegral_kernel_prod_right' (κ:=r)).lintegral_kernel_prod_right' (κ:=k)

def run (f : S × H → ℝ≥0∞) : List (Experiment H A O) → S × H → ℝ≥0∞
  | [] => f
  | e::w => value P e (run f w)

theorem run_measurable [IsSFiniteKernel P] {f : S × H → ℝ≥0∞} (hf : Measurable f)
    (w : List (Experiment H A O)) : Measurable (run P f w) := by
  induction w with
  | nil => exact hf
  | cons e w ih => exact value_measurable P e ih

structure Projects (p : S → T) : Prop where
  measured : Measurable p
  joint : ∀ s a, (P (s,a)).map (Prod.map p id) = Q (p s,a)

theorem project_value {p : S → T} (hp : Projects P Q p) {f : T × H → ℝ≥0∞}
    (hf : Measurable f) :
    value P e (f ∘ Prod.map p id) = value Q e f ∘ Prod.map p id := by
  funext x
  change _ = ∫⁻ a, ∫⁻ y, f (y.1,e.update ((x.2,a),y.2)) ∂Q (p x.1,a) ∂e.command x.2
  unfold value
  refine lintegral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [← hp.joint,lintegral_map]
  · rfl
  · exact hf.comp (measurable_fst.prodMk (e.measured.comp (by fun_prop)))
  · exact (hp.measured.comp measurable_fst).prodMk measurable_snd

theorem project_run [IsSFiniteKernel Q] {p : S → T} (hp : Projects P Q p)
    {f : T × H → ℝ≥0∞} (hf : Measurable f) (w : List (Experiment H A O)) :
    run P (f ∘ Prod.map p id) w = run Q f w ∘ Prod.map p id := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [run,run,ih,project_value P Q e hp (run_measurable Q hf w)]

end RenewableSelfRevision.Matched
