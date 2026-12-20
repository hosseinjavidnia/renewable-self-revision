import RenewableSelfRevision.Verified.Modes.Marked
import RenewableSelfRevision.HistoricalFieldClosure.Channels

/-! No change in the actual measured, switched field transition. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

variable {O : Type*} [MeasurableSpace O] {P : Measure O} [IsProbabilityMeasure P]
    {ι I E : Type*} (M : ι → Mode) {B : O → ι → Path}
    [TopologicalSpace E] (b : Background E) (c : I → ι → ℝ)

def from_wiener (w : ι → Path) (s h : ℝ≥0) (x : State I E ι) : State I E ι :=
  (x.1,b.step h x.2.1,fun i =>
    (M i).c h * (x.2.2 i+c x.1 i/(M i).a) - c x.1 i/(M i).a +
      convolution (M i) (Wiener.after s (w i)) h)

theorem hold (w : ι → Path) (s h : ℝ≥0) (x : State I E ι) :
    Field.move b M c (drivers M w) s (s+h : ℝ≥0) x = from_wiener M b c w s h x := by
  unfold Field.move from_wiener
  refine congrArg (Prod.mk x.1) (Prod.ext ?_ ?_)
  · simp
  exact funext fun i => segment (M i) (w i) _ _ s h

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Fintype ι]
    (C : Channels I) (G : Gate (E × (ι → ℝ)))

local notation "S" => Field.process b M c (C.marks G) (C.rate_cont G)

theorem physical_step (w : ι → Path) (s h : ℝ≥0) (x : State I E ι) :
    (S).move (drivers M w) s (s+h : ℝ≥0) x = from_wiener M b c w s h x :=
  hold M b c w s h x

theorem physical_transition (h : Inputs P B) (t : ℝ) (x : State I E ι)
    {f : State I E ι → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂C.kernel G b M c t x) =
      ∫⁻ o, ∫⁻ y, f y ∂(S).conditional t (drivers M (B o),x) ∂P := by
  have hp := (drivers_law M).comp (input_law h)
  have hm : Measurable (fun w => ∫⁻ y, f y ∂(S).conditional t (w,x)) :=
    hf.lintegral_kernel.comp (measurable_id.prodMk measurable_const)
  exact ((S).P_test (Noise.law ι) t x hf).trans (hp.lintegral_comp hm).symm

theorem physical_shift (w : ι → Path) (s : ℝ≥0) (t : ℝ) :
    (S).Coincide (drivers M w) (drivers M (future s w)) s 0 t := by
  have h := (Field.glue b M c (C.marks G) (C.rate_cont G) s).future
    (drivers M w) (drivers M (future s w)) t
  change (S).Coincide (Noise.glue M s (drivers M w,drivers M (future s w)))
    (drivers M (future s w)) s 0 t at h
  rw [glue_path] at h
  exact h

end RenewableSelfRevision.Modes

