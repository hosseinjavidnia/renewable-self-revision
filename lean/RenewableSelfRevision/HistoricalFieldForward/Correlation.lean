import RenewableSelfRevision.HistoricalFieldForward.OU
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

variable (x : State (Fin 6) X ι) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hp : HistoricalFieldAudit.Test f)

include hf hp in
theorem pair (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    (G₀ : Gate (Unit × (ι → ℝ))) (l : ℝ) :
    (∫ z, (f (Sample.X z s).2.2-l)*(f (Sample.X z t).2.2-l) ∂(J) x) =
    ∫ y, (f y.2.2-l)*(eval m 0 G₀ hr (t-s) (fun u => f u.2.2) y-l)
      ∂P m 0 G₀ hr s (embed 0 x.2.2) := by
  let u := t-s
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have h := Construction.realization (channels hr) G b m 0 x
  have hx := Construction.initial (channels hr) G b m 0 x
  have hv : HistoricalFieldAudit.Test (value m f u) := by
    refine ⟨value_meas m u hp.1,fun y => ?_⟩
    have hc : Continuous (fun w => Noise.free m w y u) := by unfold Noise.free;fun_prop
    exact HistoricalFieldAudit.Test.bounds
      (f:=fun w => f (Noise.free m w y u)) ⟨hp.1.comp hc.measurable,fun _ => hp.2 _⟩ _
  have he (v : ℝ) (g) (hg : HistoricalFieldAudit.Test g) :
      HistoricalFieldAudit.Test (fun z : Construction.Ω (Fin 6) X ι =>
        g (Sample.X z v).2.2) :=
    ⟨hg.1.comp (measurable_snd.comp (measurable_snd.comp (Sample.at_time _))),fun _ => hg.2 _⟩
  have ha := measurable_snd.comp (measurable_snd.comp (Sample.adapted (E:=T) s hs))
  refine Eq.trans (Stopping.centered (ℱ:=Sample.filtration T) s (he _ f hp) (he _ f hp)
    (he s _ hv) (hp.1.comp ha) (hv.1.comp ha) ?_ l) ?_
  · intro B hB
    have hh := h.2.2 s u hs hu B hB (fun y => f y.2.2)
      (hf.comp (continuous_snd.comp continuous_snd)) (fun _ => hp.2 _)
    have hst : s+u=t := by unfold u;ring
    simp_rw [hst,evaluate G b m hr _ hu hp.1] at hh
    exact hh
  let g (y : ι → ℝ) := (f y-l)*(value m f u y-l)
  have hg : Measurable g := (hp.1.sub measurable_const).mul (hv.1.sub measurable_const)
  have hm : Measurable (fun y : T => g y.2.2) :=
    hg.comp (measurable_snd.comp measurable_snd)
  have H := integral_map (μ:=(J) x) (Sample.at_time s).aemeasurable hm.aestronglyMeasurable
  rw [Stopping.marginal h hx hs] at H
  refine H.symm.trans ((evaluate G b m hr x hs hg).trans ?_)
  refine Eq.trans (evaluate G₀ (fixed Unit) m hr (embed 0 x.2.2) hs hg).symm ?_
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [g,eval,evaluate G₀ (fixed Unit) m hr _ hu hp.1,u])

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
