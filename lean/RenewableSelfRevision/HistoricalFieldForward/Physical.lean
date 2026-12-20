import RenewableSelfRevision.HistoricalFieldForward.AtZero

/-! Average over the primitive driver. The error stays uniformly controlled
without assumptions on how the marks feed back into the field. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Average
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    (S : Switch D E) (μ : Measure D) [IsProbabilityMeasure μ]

theorem representation (x : E) (t : ℝ) :
    S.P μ t x = (S.conditional t ∘ₖ
      Kernel.const Unit (μ.map (fun w => (w,x)))) () := by
  ext A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have h := S.P_test μ t x hf
  simp only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ] at h
  have hm : Measurable (fun w : D => (w,x)) := measurable_id.prodMk measurable_const
  rw [Kernel.comp_apply' _ _ _ hA,Kernel.const_apply,
    lintegral_map ((S.conditional t).measurable_coe hA) hm]
  exact h

theorem physical (x : E) (t : ℝ) {f : E → ℂ} (hf : Test f) :
    (∫ y, f y ∂S.P μ t x) =
      ∫ w, Hold.eval S.run (fun z => f z.2) t ((0,w),x) ∂μ := by
  have hi := hf.int (S.P μ t x)
  have he := hf.apply (S.conditional t)
  have hm : Measurable (fun w : D => (w,x)) := measurable_id.prodMk measurable_const
  rw [representation] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply,integral_map hm.aemeasurable
    he.1.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [Switch.conditional]
  rw [Kernel.comap_apply,Kernel.map_apply _ measurable_snd,
    integral_map measurable_snd.aemeasurable hf.1.aestronglyMeasurable]
  rfl

end Average

namespace Reaction
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)

def frozenTest (f : E → ℂ) (t : ℝ) (x : E) :=
  ∫ w, f ((L).advance ((0,w),x) t).2 ∂Noise.law ι

def mean (f : E → ℂ) (t : ℝ) (x : E) :=
  ∫ y, f y ∂C.kernel G b m c t x

theorem free_test (x : E) (t : ℝ) {f : E → ℂ} (hf : Test f) :
    Test (fun w => f ((L).advance ((0,w),x) t).2) := by
  have hm : Measurable (fun w : ι → Path => (((0:ℝ),w),x)) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  exact ⟨hf.1.comp (measurable_snd.comp (((L).advance_meas t).comp hm)),fun _ => hf.2 _⟩

theorem remainder (x : E) (t : ℝ) {f : E → ℂ} (hf : Test f) :
    Test (fun w => eval C G b m c f t ((0,w),x)) ∧
    t⁻¹ • (mean C G b m c f t x - frozenTest C G b m c f t x) =
      ∫ w, t⁻¹ • (eval C G b m c f t ((0,w),x) -
        f ((L).advance ((0,w),x) t).2) ∂Noise.law ι := by
  have hu : Test (eval C G b m c f t) := (lift_test hf).apply ((L).total t)
  have he : Test (fun w => eval C G b m c f t ((0,w),x)) :=
    ⟨hu.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const),fun _ => hu.2 _⟩
  refine ⟨he,?_⟩
  rw [integral_smul,integral_sub (he.int _) ((free_test C G b m c x t hf).int _)]
  exact congrArg (fun z => t⁻¹ • (z - frozenTest C G b m c f t x))
    (Average.physical S (Noise.law ι) x t hf)

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
