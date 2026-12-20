import RenewableSelfRevision.Verified.Modes.Mesh
/-! The continuous-path integral of a continuously differentiable deterministic weight.
It is obtained as a pathwise limit and does not differentiate the sample path. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Finset

def X (f g : ℝ → ℝ) (s t : ℝ≥0) (w : Path) :=
  parts f g (fun u => w u.toNNReal) s t

def approx (f : ℝ → ℝ) (s t : ℝ≥0) (n : ℕ) :=
  Wiener.testSum (grid s t n) n (test f s t n)

@[fun_prop] theorem approx_meas (f : ℝ → ℝ) (s t : ℝ≥0) (n : ℕ) :
    Measurable (approx f s t n) :=
  Finset.measurable_sum (range n) fun k _ => (test f s t n k).continuous.measurable.comp
    ((Wiener.eval_measurable (grid s t n (k+1))).sub (Wiener.eval_measurable (grid s t n k)))

theorem approx_limit {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {s t : ℝ≥0} (h : s ≤ t) (w : Path) :
    Tendsto (fun n => approx f s t n w) atTop (𝓝 (X f g s t w)) := by
  simp_rw [approx,sum_form]
  exact uniform_limit hd hg (show Continuous (fun u : ℝ => w u.toNNReal) by fun_prop) h

theorem X_meas {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {s t : ℝ≥0} (h : s ≤ t) : Measurable (X f g s t) :=
  measurable_of_tendsto_metrizable (approx_meas f s t)
    (tendsto_pi_nhds.mpr (approx_limit hd hg h))

theorem X_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (w : Path) :
    Continuous (fun s : ℝ≥0 => X f g 0 s w) := by
  have hw : Continuous (fun u : ℝ => w u.toNNReal) := by fun_prop
  have hi := intervalIntegral.continuous_primitive
    (μ:=volume) (fun a b => (hg.mul hw).intervalIntegrable a b) 0
  unfold X parts
  simp only [NNReal.coe_zero]
  exact (((hf.comp continuous_subtype_val).mul (hw.comp continuous_subtype_val)).sub
    continuous_const).sub (hi.comp continuous_subtype_val)

theorem X_add {f g : ℝ → ℝ} (hg : Continuous g) (s t u : ℝ≥0) (w : Path) :
    X f g s t w + X f g t u w = X f g s u w := by
  have hw : Continuous (fun r : ℝ => w r.toNNReal) := by fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((hg.mul hw).intervalIntegrable (μ:=volume) s t)
    ((hg.mul hw).intervalIntegrable t u)
  unfold X parts
  rw [← hi]
  ring

theorem testVar_limit {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {s t : ℝ≥0} (h : s ≤ t) :
    Tendsto (fun n => (Wiener.testVar scalar (grid s t n) n (test f s t n) : ℝ)) atTop
      (𝓝 (∫ x in (s:ℝ)..(t:ℝ), f x ^ 2)) := by
  let d := fun x => 2 * f x * g x
  have hd' (x) : HasDerivAt (fun u => f u ^ 2) (d x) x := by
    simpa [d,Pi.pow_def] using (hd x).pow 2
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hc : Continuous d := by unfold d; fun_prop
  have e : (∫ x in (s:ℝ)..(t:ℝ), f x ^ 2) = parts (fun x => f x ^ 2) d id s t := by
    have hu := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u:=fun x => f x ^ 2) (v:=id) (v':=fun _ => 1) (fun x _ => hd' x)
      (fun x _ => hasDerivAt_id x) (hc.intervalIntegrable s t)
      (continuous_const.intervalIntegrable _ _)
    simpa [parts] using hu
  simp_rw [var_form]
  rw [e]
  exact uniform_limit hd' hc continuous_id h

end RenewableSelfRevision.Modes

