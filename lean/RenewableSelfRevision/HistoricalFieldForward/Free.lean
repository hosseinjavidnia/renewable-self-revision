import RenewableSelfRevision.HistoricalFieldForward.Feedback
import RenewableSelfRevision.HistoricalFieldForward.ClassicalLaw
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

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem free (x : T) {t : ℝ} (ht : 0 ≤ t) :
    ((K) t x).map (fun y => y.2.2) = (Noise.law ι).map (fun w => Noise.free m w x.2.2 t) := by
  ext A hA
  have hm : Measurable (fun y : T => y.2.2) := measurable_snd.comp measurable_snd
  have hn : Measurable (fun w => Noise.free m w x.2.2 t) := by
    apply Continuous.measurable;unfold Noise.free;fun_prop
  let f := (fun y : T => y.2.2) ⁻¹' A
  let g := f.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator (hm hA)
  have he (w : ι → Path) : (∫⁻ y, g y ∂(S).conditional t (w,x)) =
      A.indicator (fun _ => (1:ℝ≥0∞)) (Noise.free m w x.2.2 t) := by
    let Q (z : Lift (ι → Path) T) := z.1.2 = w ∧ z.2.2.2 = Noise.free m w x.2.2 z.1.1
    have hs : Q ((0,w),x) := by simp [Q]; ext i;simp [Noise.free,Noise.move_start]
    have hf (z u) (h : Q z) (_ : (L).now z ≤ u) : Q ((L).advance z u) := by
      refine ⟨h.1,?_⟩
      change (fun i => Noise.move (m i) 0 (z.1.2 i) z.1.1 u (z.2.2.2 i)) = Noise.free m w x.2.2 u
      rw [h.1,h.2]
      ext i
      simp only [Noise.free,Noise.move_restart]
    have hj (z) (h : Q z) : ∀ᵐ y ∂(L).mark z, Q y := by
      filter_upwards [(channels hr).conserve G b m 0 z] with y hy
      simpa only [Q,hy.1,hy.2] using h
    let d := A.indicator (fun _ => (1:ℝ≥0∞)) (Noise.free m w x.2.2 t)
    have hh (z) (hz : Q z) (hu : (L).now z = t) : g z.2 = d := by
      change A.indicator (fun _ => (1:ℝ≥0∞)) z.2.2.2 = _
      rw [hz.2,show z.1.1 = t from hu]
    rw [(S).conditional_test _ _ _ hg]
    have e := le_antisymm ((L).invariant Q hf hj ((0,w),x) t hs ht (hg.comp measurable_snd) (measurable_const (a:=d))
      (fun z hz hu => (hh z hz hu).le)) ((L).invariant Q hf hj ((0,w),x) t hs ht measurable_const (hg.comp measurable_snd)
      (fun z hz hu => (hh z hz hu).ge))
    simpa using e
  have e := (S).P_test (Noise.law ι) t x hg
  rw [Measure.map_apply hm hA]
  simp_rw [he] at e
  rw [← lintegral_map (measurable_const.indicator hA) hn] at e
  simpa only [g,f,lintegral_indicator (hm hA),lintegral_indicator hA,lintegral_const,
    one_mul,Measure.restrict_apply_univ] using e

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
