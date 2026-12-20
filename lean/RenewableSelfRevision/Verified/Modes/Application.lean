import RenewableSelfRevision.Verified.Modes.Vector
/-! Product-law identification as continuous functions, together with independent marks. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Noise

theorem conv_cont (m : Mode) (w : Path) : Continuous (convolution m w) := by
  have e : convolution m w = fun t =>
      m.c t * driver m w (m.U t) + m.c t * (m.σ * w 0) := by
    funext t
    have hu := (term_eq m w t).trans (identity m w t)
    rw [Noise.term,Real.toNNReal_coe] at hu
    exact (eq_sub_iff_add_eq.mp hu).symm
  rw [e]
  fun_prop

theorem conv_meas (m : Mode) (t : ℝ≥0) : Measurable (fun w : Path => convolution m w t) := by
  have e : (fun w : Path => convolution m w t) = fun w =>
      m.c t * driver m w (m.U t) + m.c t * (m.σ * w 0) := by
    funext w
    have hu := (term_eq m w t).trans (identity m w t)
    rw [Noise.term,Real.toNNReal_coe] at hu
    exact (eq_sub_iff_add_eq.mp hu).symm
  rw [e]
  exact (measurable_const.mul ((Wiener.eval_measurable _).comp (driver_meas m))).add
    (measurable_const.mul (measurable_const.mul (Wiener.eval_measurable _)))

variable {ι : Type*} (M : ι → Mode)

def ordinary (w : ι → Path) (i : ι) : Path :=
  ⟨convolution (M i) (w i),conv_cont _ _⟩
def installed (w : ι → Path) (i : ι) : Path :=
  ⟨fun t => Noise.z M w t i, by unfold z term; fun_prop⟩

@[fun_prop] theorem ordinary_meas : Measurable (ordinary M) :=
  measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_iff_eval _).mpr fun t =>
    (conv_meas (M i) t).comp (measurable_pi_apply i)
@[fun_prop] theorem installed_meas : Measurable (installed M) := by
  apply measurable_pi_iff.mpr
  intro i
  apply (ContinuousMap.measurable_iff_eval _).mpr
  intro t
  exact measurable_const.mul ((Wiener.eval_measurable _).comp (measurable_pi_apply i))

theorem plug (w : ι → Path) (h : ∀ i, w i 0 = 0) :
    installed M (drivers M w) = ordinary M w := by
  ext i t
  exact physical (M i) (w i) (h i) t

variable [Fintype ι]

theorem starts : ∀ᵐ w ∂Noise.law ι, ∀ i, w i 0 = 0 :=
  ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : ι => BM) i).quasiMeasurePreserving.ae
    (Wiener.starts_zero scalar)

theorem process_law :
    (Noise.law ι).map (ordinary M) = (Noise.law ι).map (installed M) := by
  calc
    _ = (Noise.law ι).map (installed M ∘ drivers M) := Measure.map_congr
      (by filter_upwards [starts] with w hw; exact (plug M w hw).symm)
    _ = _ := by
      rw [← Measure.map_map (installed_meas M) (drivers_law M).measurable,(drivers_law M).map_eq]

theorem canonical :
    (Wiener.base ι).map (ordinary M ∘ fun w => fun i => raw (w i)) =
      (Noise.law ι).map (installed M) := by
  rw [← Measure.map_map (ordinary_meas M) raw_drivers.measurable,
    raw_drivers.map_eq,process_law]

theorem marks {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.map (drivers M) id)
      ((Noise.law ι).prod ν) ((Noise.law ι).prod ν) :=
  (drivers_law M).prod (MeasurePreserving.id ν)

theorem marked_law {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν] :
    ((Noise.law ι).prod ν).map (Prod.map (ordinary M) id) =
      ((Noise.law ι).prod ν).map (Prod.map (installed M) id) := by
  rw [← Measure.map_prod_map _ _ (ordinary_meas M) measurable_id,
    ← Measure.map_prod_map _ _ (installed_meas M) measurable_id,process_law]

theorem external {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]
    {ν : Measure D} [IsProbabilityMeasure ν] {P : Measure O}
    {B : O → ι → Path} {A : O → D} (hB : MeasurePreserving B P (Noise.law ι))
    (hA : MeasurePreserving A P ν) (hi : IndepFun B A P) :
    MeasurePreserving (fun x => (drivers M (B x),A x)) P ((Noise.law ι).prod ν) := by
  haveI : IsProbabilityMeasure P := ⟨by
    simpa using hA.measure_preimage (s:=univ) MeasurableSet.univ.nullMeasurableSet⟩
  have hm := hB.measurable.prodMk hA.measurable
  have e := (indepFun_iff_map_prod_eq_prod_map_map hB.measurable.aemeasurable
    hA.measurable.aemeasurable).mp hi
  rw [hB.map_eq,hA.map_eq] at e
  exact (marks M ν).comp ⟨hm,e⟩

end RenewableSelfRevision.Modes

