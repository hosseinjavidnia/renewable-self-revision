import RenewableSelfRevision.Verified.Modes.Convolution
import RenewableSelfRevision.HistoricalFieldClosure.Endpoint

/-! The exact driver product and splice used by the physical model. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Noise

theorem rejoin (m : Mode) (s : ℝ≥0) (w : Path) :
    Noise.join m s (driver m w, driver m (Wiener.after s w)) = driver m w := by
  ext u
  obtain ⟨t,rfl⟩ : ∃ t, m.U t = u := ⟨inv m u,clock_inv m u⟩
  rcases le_total t s with h|h
  · rw [join_past m s _ _ h]
    simp [rescale,Wiener.amplify,Wiener.speed]
  obtain ⟨r,rfl⟩ := exists_add_of_le h
  have e : (m.c s)⁻¹ = exp (m.a*s) := by
    rw [Mode.c,neg_mul,exp_neg,inv_inv]
  rw [add_comm s r,join_future,e,add_comm r s]
  exact (eq_add_of_sub_eq' (driver_shift m w s r)).symm

variable {ι : Type*} (M : ι → Mode)

def drivers (w : ι → Path) (i : ι) := driver (M i) (w i)
def stop (s : ℝ≥0) (w : ι → Path) (i : ι) := Wiener.stopped s (w i)
def future (s : ℝ≥0) (w : ι → Path) (i : ι) := Wiener.after s (w i)

@[fun_prop] theorem stop_meas (s : ℝ≥0) : Measurable (stop (ι:=ι) s) :=
  measurable_pi_iff.mpr fun i => (Wiener.stopped_measurable s).comp (measurable_pi_apply i)
@[fun_prop] theorem future_meas (s : ℝ≥0) : Measurable (future (ι:=ι) s) :=
  measurable_pi_iff.mpr fun i => (Wiener.after_measurable s).comp (measurable_pi_apply i)

variable [Fintype ι]
theorem drivers_law : MeasurePreserving (drivers M) (Noise.law ι) (Noise.law ι) :=
  measurePreserving_pi (fun _ => BM) (fun _ => BM) (fun i => driver_law (M i))

theorem future_law (s : ℝ≥0) :
    MeasurePreserving (future s) (Noise.law ι) (Noise.law ι) :=
  measurePreserving_pi (fun _ => BM) (fun _ => BM) (fun _ => Wiener.after_law scalar s)

theorem restart_law (s : ℝ≥0) :
    MeasurePreserving (drivers M ∘ future s) (Noise.law ι) (Noise.law ι) :=
  (drivers_law M).comp (future_law s)

omit [Fintype ι] in
theorem glue_path (s : ℝ≥0) (w : ι → Path) :
    Noise.glue M s (drivers M w, drivers M (future s w)) = drivers M w :=
  funext fun i => rejoin (M i) s (w i)

theorem stopped_law (s : ℝ≥0) :
    (Noise.law ι).map (stop s) = Measure.pi (fun _ : ι => BM.map (Wiener.stopped s)) := by
  haveI : IsProbabilityMeasure (BM.map (Wiener.stopped s)) :=
    ⟨by rw [Measure.map_apply (Wiener.stopped_measurable s) .univ]; simp⟩
  exact (measurePreserving_pi (fun _ => BM) (fun _ => BM.map (Wiener.stopped s))
    (f:=fun _ => Wiener.stopped s) (fun _ => ⟨Wiener.stopped_measurable s,rfl⟩)).map_eq

theorem split (s : ℝ≥0) :
    MeasurePreserving (fun w => (stop s w, future s w))
      (Noise.law ι) (((Noise.law ι).map (stop s)).prod (Noise.law ι)) := by
  haveI : IsProbabilityMeasure (BM.map (Wiener.stopped s)) :=
    ⟨by rw [Measure.map_apply (Wiener.stopped_measurable s) .univ]; simp⟩
  rw [stopped_law s]
  have h : MeasurePreserving (fun w : Path => (Wiener.stopped s w,Wiener.after s w)) BM
      ((BM.map (Wiener.stopped s)).prod BM) :=
    ⟨(Wiener.stopped_measurable s).prodMk (Wiener.after_measurable s),Wiener.split_law scalar s⟩
  exact (measurePreserving_arrowProdEquivProdArrow Path Path ι
    (fun _ => BM.map (Wiener.stopped s)) (fun _ => BM)).comp
      (measurePreserving_pi (fun _ => BM) (fun _ => (BM.map (Wiener.stopped s)).prod BM)
       (fun _ => h))

theorem independent_future (s : ℝ≥0) :
    IndepFun (stop s) (drivers M ∘ future s) (Noise.law ι) := by
  haveI : IsProbabilityMeasure ((Noise.law ι).map (stop s)) :=
    ⟨by rw [Measure.map_apply (stop_meas s) .univ]; simp⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map (stop_meas s).aemeasurable
    (restart_law M s).measurable.aemeasurable).mpr
  rw [(restart_law M s).map_eq]
  exact (((MeasurePreserving.id _).prod (drivers_law M)).comp (split s)).map_eq

end RenewableSelfRevision.Modes

