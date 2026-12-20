import RenewableSelfRevision.Verified.Modes.Shift
/-! All finite increment laws and the continuous-path identification. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Noise
variable (m : Mode)

def difference (s t : ℝ≥0) (w : Path) := driver m w t - driver m w s

theorem difference_law {s t : ℝ≥0} (h : s ≤ t) :
    MeasurePreserving (difference m s t) BM (Wiener.stepLaw scalar (t-s)) := by
  have e : difference m s t = delta m (inv m s) (inv m t) :=
    funext fun w => driver_inc m w s t
  rw [e]
  refine X_law (derivative m) (continuous_slope m) (inv_mono m h) _ ?_
  rw [duration m (inv_mono m h),clock_inv,clock_inv]

theorem difference_future {s t : ℝ≥0} (h : s ≤ t) :
    difference m s t =
      (fun w : Path => exp (m.a * inv m s) * delta m 0 (inv m t - inv m s) w) ∘
        Wiener.after (inv m s) := by
  funext w
  rw [difference,driver_inc]
  have e := shift m w (inv m s) (inv m t-inv m s)
  rw [add_tsub_cancel_of_le (inv_mono m h)] at e
  exact e

def increments (r : ℕ → ℝ≥0) (n : ℕ) := Wiener.deltas r n ∘ driver m

@[fun_prop] theorem increments_meas (r : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (increments m r n) :=
  (Wiener.deltas_measurable r n).comp (driver_meas m)

theorem independent_step {r : ℕ → ℝ≥0} (hr : Monotone r) (n : ℕ) :
    IndepFun (increments m r n) (difference m (r n) (r (n+1))) BM := by
  have e : increments m r n = increments m r n ∘ Wiener.stopped (inv m (r n)) := by
    funext w i
    change driver m w (r (i.val+1)) - driver m w (r i.val) = _ - _
    exact (congrArg₂ (·-·) (driver_stop m w _ (hr i.isLt))
      (driver_stop m w _ (hr i.isLt.le))).symm
  rw [e,difference_future m (hr (Nat.le_succ n))]
  exact (Wiener.split_independent scalar _).comp (increments_meas m r n)
    (measurable_const.mul (delta_meas m (zero_le _)))

theorem increments_law {r : ℕ → ℝ≥0} (hr : Monotone r) (n : ℕ) :
    BM.map (increments m r n) =
      Measure.pi (fun i : Fin n => Wiener.stepLaw scalar (Wiener.dt r i.val)) := by
  induction n with
  | zero =>
    symm
    apply Measure.pi_eq
    intro a ha
    rw [Measure.map_apply (increments_meas m r 0) (.univ_pi ha)]
    have e : univ.pi a = (univ : Set (Fin 0 → ℝ)) := by ext; simp
    rw [e]
    simp
  | succ n ih =>
    symm
    apply Measure.pi_eq
    intro a ha
    let A : Fin n → Set ℝ := fun i => a i.castSucc
    have hA (i) : MeasurableSet (A i) := ha _
    let B : Set ℝ := a (Fin.last n)
    have hB : MeasurableSet B := ha _
    have cut : increments m r (n+1) ⁻¹' (univ.pi a) =
        increments m r n ⁻¹' (univ.pi A) ∩ difference m (r n) (r (n+1)) ⁻¹' B := by
      ext w
      simp only [mem_preimage,mem_inter_iff,mem_univ_pi,Fin.forall_fin_succ']
      rfl
    have last := difference_law m (hr (Nat.le_succ n))
    rw [Measure.map_apply (increments_meas m r (n+1)) (.univ_pi ha),cut,
      (independent_step m hr n).measure_inter_preimage_eq_mul _ _ (.univ_pi hA) hB,
      ← Measure.map_apply (increments_meas m r n) (.univ_pi hA),ih,Measure.pi_pi,
      last.measure_preimage hB.nullMeasurableSet,Fin.prod_univ_castSucc]
    rfl

theorem driver_law : MeasurePreserving (driver m) BM BM :=
  Wiener.identify scalar (driver_meas m) (Eventually.of_forall (driver_zero m))
    (fun _ hr n => increments_law m hr n)

end RenewableSelfRevision.Modes

