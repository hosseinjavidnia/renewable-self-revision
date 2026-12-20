import RenewableSelfRevision.HistoricalTransitionAudit.Contacts
import RenewableSelfRevision.HistoricalDynamics.Origin

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Contacts
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {k t : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ}

theorem four (hk : 0 < k) (ht : 0 < t) :
    0 < 1-exp (-(k*t))*∑ j ∈ range 4,(k*t)^j/j.factorial ∧
    Hardware.Bearing.traverse k 4 t = 1-exp (-(k*t))*∑ j ∈ range 4,(k*t)^j/j.factorial := by
  have he : Hardware.Bearing.traverse k 4 t =
      1-exp (-(k*t))*∑ j ∈ range 4,(k*t)^j/j.factorial := by
    rw [Hardware.Bearing.erlang,Response.cdf,mul_sum]
    rfl
  exact ⟨he ▸ erlangPositive hk ht 3,he⟩

theorem finiteCycle (hk : 0 < k) (hm : Measurable T) (ht : ∀ᵐ w ∂μ,0 ≤ T w)
    (hc : ∀ t > 0,μ.real {w | T w ≤ t} = Hardware.Bearing.traverse k 4 t) :
    (∫⁻ w,ENNReal.ofReal (T w) ∂μ) = ENNReal.ofReal (4/k) := by
  let f (t : ℝ) := ∑ j ∈ range 4,poisson (k*t) j
  have hn : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi 0))] f :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t h =>
      sum_nonneg fun j _ => poisson_nn (mul_nonneg hk.le h.le) j)
  have he : (∫⁻ w,ENNReal.ofReal (T w) ∂μ) =
      ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (f t) := by
    rw [lintegral_eq_lintegral_meas_lt _ ht hm.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hu
    have hu' := hc t hu
    rw [Hardware.Bearing.erlang] at hu'
    have hh : μ.real {w | t < T w}=f t := by
      rw [show {w | t < T w} = {w | T w ≤ t}ᶜ by ext;simp,
        measureReal_compl (measurableSet_le hm measurable_const),measureReal_univ_eq_one,
        hu',sub_sub_cancel]
      rfl
    rw [←hh,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hi (j : ℕ) (_ : j ∈ range 4) :
      IntegrableOn (fun t => poisson (k*t) j) (Set.Ioi 0) := by
    by_contra hm
    have hh := HistoricalSignalAudit.Occupation.poisson_area hk j
    rw [integral_undef hm] at hh
    exact inv_ne_zero hk.ne' hh.symm
  rw [he,←ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum _ hi) hn]
  rw [integral_finset_sum _ hi]
  simp [HistoricalSignalAudit.Occupation.poisson_area hk,div_eq_mul_inv]

theorem trial {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    let a := s/(s+d)
    let p := a^3
    let t := 1/s+(1+a+a^2)/(s+d)
    (Remote.Entry.contest s d).real Remote.Entry.contact = a ∧
    HasSum (fun n : ℕ => (1-p)^n*p) 1 ∧
    HasSum (fun n : ℕ => (1-p)^n*t) (t/p) := by
  have ha := div_pos hs (add_pos hs hd)
  have hv : s/(s+d)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp := pow_pos ha 3
  have hu := pow_le_one₀ ha.le hv.le (n:=3)
  have he := hasSum_geometric_of_lt_one (sub_nonneg.mpr hu) (by linarith)
  rw [sub_sub_cancel] at he
  refine ⟨Remote.Entry.win hs hd,?_,?_⟩
  · convert he.mul_right ((s/(s+d))^3) using 1
    field_simp
  simpa only [←div_eq_inv_mul] using he.mul_right (1/s+(1+s/(s+d)+(s/(s+d))^2)/(s+d))

end RenewableSelfRevision.HistoricalTransitionAudit.Contacts
