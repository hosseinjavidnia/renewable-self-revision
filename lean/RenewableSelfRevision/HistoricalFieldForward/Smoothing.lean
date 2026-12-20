import RenewableSelfRevision.HistoricalFieldForward.Forward

/-! No Lebesgue-null subset of the mode coordinates can have positive
mass at a positive time. Split off a final shrinking interval. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Gaussian
open HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι] (m : ι → Mode) (c y : ι → ℝ)

theorem scalar (a : Mode) (d x : ℝ) (t : ℝ≥0) :
    MeasurePreserving (fun w => Noise.move a d w 0 t x) Noise.BM
      (gaussianReal (a.c t*(x+d/a.a)-d/a.a) (a.var t)) := by
  let b := a.c t*(x+d/a.a)-d/a.a
  have he : (fun w => Noise.move a d w 0 t x) = (fun z => b + z) ∘ Noise.innovation a t := by
    funext w
    simp [Noise.move_formula,Noise.innovation,b,Noise.attenuation,Mode.c]
  have hm : Measurable (Noise.innovation a t) := by
    unfold Noise.innovation
    fun_prop
  rw [he]
  refine ⟨measurable_const.add hm,?_⟩
  rw [← Measure.map_map (by fun_prop) hm,(Noise.innovation_law _ _).map_eq,
    gaussianReal_map_const_add,zero_add]

theorem null {t : ℝ} (ht : 0 < t) {A : Set (ι → ℝ)} (ha : volume A = 0) :
    ∀ᵐ w ∂Noise.law ι, (fun i => Noise.move (m i) (c i) (w i) 0 t (y i)) ∉ A := by
  let T : ℝ≥0 := ⟨t,ht.le⟩
  let b (i : ι) : Path :=
    ContinuousMap.const _ ((m i).c T*(y i+c i/(m i).a)-c i/(m i).a)
  have he : MeasurePreserving
      (fun w i => Noise.move (m i) (c i) (w i) 0 t (y i))
      (Noise.law ι) (endpointMeasure m T b) :=
    measurePreserving_pi _ _ (fun i => scalar (m i) (c i) (y i) T)
  have hz : endpointMeasure m T b A = 0 := by
    rw [density_law m T b (show 0 < T from ht)]
    exact withDensity_absolutelyContinuous _ _ ha
  have hh : ∀ᵐ z ∂endpointMeasure m T b, z ∉ A := by simpa [ae_iff] using hz
  rw [← he.map_eq] at hh
  exact ae_of_ae_map he.measurable.aemeasurable hh

end Gaussian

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

theorem small_null (x : E) {t : ℝ} (ht : 0 < t)
    {A : Set (ι → ℝ)} (hm : MeasurableSet A) (ha : volume A = 0) :
    C.kernel G b m c t x {y | y.2.2 ∈ A} ≤ ENNReal.ofReal ((M).B*t) := by
  let U := {y : E | y.2.2 ∈ A}
  have hu : MeasurableSet U := (measurable_snd.comp measurable_snd) hm
  let f := U.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hu
  have he := (S).P_test (Noise.law ι) t x hf
  simp only [f,lintegral_indicator hu,lintegral_const,one_mul,Measure.restrict_apply_univ] at he
  refine he.le.trans (le_trans (lintegral_mono_ae ?_) (show
    (∫⁻ _ : ι → Path, ENNReal.ofReal ((M).B*t) ∂Noise.law ι) ≤ _ by simp))
  filter_upwards [Gaussian.null m (c x.1) x.2.2 ht ha] with w hw
  let z : H := ((0,w),x)
  have hh : (S).conditional t (w,x) U = (L).total t z (Prod.snd ⁻¹' U) := by
    rw [Switch.conditional,Kernel.comap_apply,Kernel.map_apply' _ measurable_snd _ hu]
  change (S).conditional t (w,x) U ≤ _
  rw [hh,(L).renew _ _ (measurable_snd hu),(L).silent_event _ _ (measurable_snd hu),
    indicator_of_notMem (show (L).advance z t ∉ Prod.snd ⁻¹' U from hw),mul_zero,zero_add]
  refine (lintegral_mono (fun y => prob_le_one)).trans ?_
  rw [lintegral_const,one_mul]
  have h := (L).first_bound (x:=z) (a:=0) le_rfl (show (L).now z ≤ t from ht.le)
  exact h.trans (ENNReal.ofReal_le_ofReal (by
    change 1-exp (-((M).B*(t-0))) ≤ (M).B*t
    rw [sub_zero]
    linarith [Real.add_one_le_exp (-((M).B*t))]))

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
