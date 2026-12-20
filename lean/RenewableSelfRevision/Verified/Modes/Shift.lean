import RenewableSelfRevision.Verified.Modes.Clock
/-! An explicit causal change of Wiener paths. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Finset
variable (m : Mode)

def delta (s t : ℝ≥0) : Path → ℝ := X (weight m) (slope m) s t

def driver (w : Path) : Path :=
  ⟨fun u => delta m 0 (inv m u) w,
    (X_cont (continuous_weight m) (continuous_slope m) w).comp (inv_cont m)⟩

@[fun_prop] theorem delta_meas {s t : ℝ≥0} (h : s ≤ t) : Measurable (delta m s t) :=
  X_meas (derivative m) (continuous_slope m) h

@[fun_prop] theorem driver_meas : Measurable (driver m) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => delta_meas m (zero_le _)

@[simp] theorem driver_zero (w : Path) : driver m w 0 = 0 := by
  simp [driver,delta,X,parts]

theorem driver_inc (w : Path) (s t : ℝ≥0) :
    driver m w t - driver m w s = delta m (inv m s) (inv m t) w := by
  exact sub_eq_of_eq_add' (X_add (f:=weight m) (continuous_slope m) 0 (inv m s) (inv m t) w).symm

theorem driver_clock (w : Path) (s t : ℝ≥0) :
    driver m w (m.U t) - driver m w (m.U s) = delta m s t w := by
  rw [driver_inc,inv_clock,inv_clock]

theorem driver_stop (w : Path) (s : ℝ≥0) {t : ℝ≥0} (h : t ≤ s) :
    driver m (Wiener.stopped (inv m s) w) t = driver m w t := by
  have ht := inv_mono m h
  have he (u : ℝ) (hu : u ≤ inv m t) :
      Wiener.stopped (inv m s) w u.toNNReal = w u.toNNReal := by
    exact congrArg w (min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hu.trans
      (NNReal.coe_le_coe.mpr ht))))
  change delta m 0 (inv m t) _ = _
  unfold driver delta X parts
  simp only [ContinuousMap.coe_mk,NNReal.coe_zero,he _ le_rfl,he 0 (NNReal.coe_nonneg _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (NNReal.coe_nonneg _)] at hx
  exact congrArg (fun y => slope m x * y) (he x hx.2)

theorem shift (w : Path) (s h : ℝ≥0) :
    delta m s (s+h) w = exp (m.a*s) * delta m 0 h (Wiener.after s w) := by
  have eq (n k : ℕ) : grid s (s+h) n k = s + grid 0 h n k := by
    simp [grid]
  have e (n : ℕ) : approx (weight m) s (s+h) n w =
      exp (m.a*s) * approx (weight m) 0 h n (Wiener.after s w) := by
    unfold approx Wiener.testSum
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp [test,weight,Wiener.after,ticks,eq,mul_add,exp_add]
    ring
  exact tendsto_nhds_unique
    ((approx_limit (derivative m) (continuous_slope m) (le_self_add (a:=s) (b:=h)) w).congr'
      (Eventually.of_forall e))
    (tendsto_const_nhds.mul (approx_limit (derivative m) (continuous_slope m) (zero_le h)
      (Wiener.after s w)))

theorem driver_shift (w : Path) (s h : ℝ≥0) :
    driver m w (m.U (s+h)) - driver m w (m.U s) =
      exp (m.a*s) * driver m (Wiener.after s w) (m.U h) := by
  rw [driver_clock,shift]
  simp [driver]

end RenewableSelfRevision.Modes

