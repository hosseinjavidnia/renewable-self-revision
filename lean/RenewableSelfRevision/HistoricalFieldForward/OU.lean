import RenewableSelfRevision.HistoricalFieldForward.Free
import RenewableSelfRevision.HistoricalFieldAudit.Gaussian
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Gaussian
open HistoricalFieldPaths HistoricalFieldAudit Cycle
open scoped NNReal
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    (G : Gate (X × (ι → ℝ))) (b : Background X) (m : ι → Mode) {r : ℝ} (hr : 0 < r)
local notation "T" => State (Fin 6) X ι
local notation "K" => Channels.kernel (channels hr) G b m 0
local notation "S" => Channels.law (channels hr) G b m 0
local notation "L" => Switch.run (Channels.law (channels hr) G b m 0)
local notation "J" => Construction.law (channels hr) G b m 0

def value (f : (ι → ℝ) → ℝ) (t : ℝ) (z : ι → ℝ) :=
  ∫ w, f (Noise.free m w z t) ∂Noise.law ι

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem evaluate (x : T) {t : ℝ} (ht : 0 ≤ t) {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    (∫ y, f y.2.2 ∂(K) t x) = value m f t x.2.2 := by
  have hm : Measurable (fun y : T => y.2.2) := measurable_snd.comp measurable_snd
  have hn : Measurable (fun w => Noise.free m w x.2.2 t) := by
    apply Continuous.measurable;unfold Noise.free;fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,free G b m hr x ht,
    integral_map hn.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem value_meas (t : ℝ) {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (value m f t) := by
  have hc : Continuous (fun z : (ι → ℝ) × (ι → Path) => Noise.free m z.2 z.1 t) := by
    unfold Noise.free;fun_prop
  have hh : StronglyMeasurable (Function.uncurry (fun y w => f (Noise.free m w y t))) :=
    (hf.comp hc.measurable).stronglyMeasurable
  exact hh.integral_prod_right.measurable

theorem eq_value (t : ℝ≥0) {f : (ι → ℝ) → ℝ} (hf : HistoricalFieldAudit.Test f) :
    (∫ y, value m f t y ∂equilibrium m) = ∫ y, f y ∂equilibrium m := by
  have hp : MeasurePreserving (fun w : Wiener.Sample ι => fun i => raw (w i))
      (Wiener.base ι) (Noise.law ι) := measurePreserving_pi _ _ (fun i => raw_law)
  refine Eq.trans ?_ (equilibrium_test m t hf)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hc : Measurable (fun w => Noise.free m w y t) := by
    apply Continuous.measurable;unfold Noise.free;fun_prop
  have he (w : ι → Path) (hw : Noise.z m w 0 = 0) :
      Noise.free m w y t = fun i => (m i).c t*y i + Noise.z m w t i := by
    ext i
    have hh : Noise.term (m i) (w i) 0 = 0 := congrFun hw i
    simp [Noise.free,Noise.move,hh,Noise.z,Noise.attenuation,Mode.c]
  unfold value
  rw [← hp.map_eq,integral_map (f:=fun w => f (Noise.free m w y t)) hp.measurable.aemeasurable (hf.1.comp hc).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hp.quasiMeasurePreserving.ae (origin m)] with w hw
  rw [he _ hw]
  simp_rw [Noise.z_nn]
  rfl

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
