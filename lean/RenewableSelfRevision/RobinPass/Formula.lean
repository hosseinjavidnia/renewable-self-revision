import RenewableSelfRevision.RobinPass.Width

/-! The terminal score may have noise invisible to the resource.
Only the projected drift and the total score variance enter the formula. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient Service Upper MeasureTheory Filter Topology

def loss (eigen : ℝ → ℝ) (v w m : ℝ) :=
  m^2/(2*v) + v/(2*w^2)*eigen (m*w/v)

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)
  (eigen : ℝ → ℝ)
  (hu : ∀ b, Above b (-eigen b/2)) (hl : ∀ b, Below b (-eigen b/2))
  {w σ : ℝ}

theorem scalar_compare (hw : 0 < w) (hσ : 0 < σ) (hv : variance R D = σ^2) :
    (energy D g:ℝ)/2 - fullPressure R (interval w) D g =
      (R (drift D g) ()/σ)^2/2 -
        fullPressure (σ • X) (interval w) L (price (R (drift D g) ()/σ)) := by
  let b := R (drift D g) ()/σ
  have he : R (drift D g) = (σ • X) (drift L (price b)) := by
    rw [standard_drift]
    ext i
    cases i
    exact (mul_div_cancel₀ _ hσ.ne').symm
  have hg := box_geometry (κ:=Unit)
  have h := drift_loss_limit R _ D g (dilate_down hw hg.down) (dilate_nonneg hw hg.nn)
    (interval_closed w) hw (interval_start hw)
  have h' := drift_loss_limit (σ • X) _ L (price b) (dilate_down hw hg.down)
    (dilate_nonneg hw hg.nn) (interval_closed w) hw (interval_start hw)
  rw [standard_price] at h'
  simp only [survival,window,scalar_law R D σ hv,he] at h
  exact tendsto_nhds_unique h h'

include hu hl in
theorem interval_formula (hv : 0 < variance R D) (hw : 0 < w) :
    fullPressure R (interval w) D g =
      (energy D g:ℝ)/2 - loss eigen (variance R D) w (R (drift D g) ()) := by
  let σ := Real.sqrt (variance R D)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have he : variance R D = σ^2 := (Real.sq_sqrt hv.le).symm
  have h := scalar_compare R D g hw hσ he
  rw [pressure_smul hσ hw,pressure_eq (hu _) (hl _)] at h
  rw [loss,he]
  have e : w/σ*(R (drift D g) ()/σ) = R (drift D g) ()*w/σ^2 := by
    field_simp
  rw [e] at h
  refine eq_sub_iff_add_eq.mpr ?_
  have h' : (R (drift D g) ()/σ)^2/2 - (-eigen (R (drift D g) ()*w/σ^2)/2)/(w/σ)^2 =
      (R (drift D g) ())^2/(2*σ^2) + σ^2/(2*w^2)*eigen (R (drift D g) ()*w/σ^2) := by
    field_simp
    ring
  linarith

include hu hl in
theorem unit_formula (hv : 0 < (energy D ((ContinuousLinearMap.proj ()).comp R):ℝ)) :
    fullPressure R (box Unit) D g = (energy D g:ℝ)/2 -
      ((R (drift D g) ())^2/(2*variance R D) +
        variance R D/2 * eigen (R (drift D g) ()/variance R D)) := by
  have he : interval 1 = box Unit := by ext; simp [interval,dilate]
  simpa only [he,loss,one_pow,mul_one] using interval_formula R D g eigen hu hl hv one_pos

include hu hl in
theorem interval_rate (hv : 0 < variance R D) (hw : 0 < w) :
    Tendsto (fun T => Real.log (fullMass R (interval w) D g T)/T) atTop
      (𝓝 ((energy D g:ℝ)/2 - loss eigen (variance R D) w (R (drift D g) ()))) := by
  rw [← interval_formula R D g eigen hu hl hv hw]
  exact interval_limit hw R D g

end RenewableSelfRevision.RobinPass
