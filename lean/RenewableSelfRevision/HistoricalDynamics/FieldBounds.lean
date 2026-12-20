import RenewableSelfRevision.HistoricalDynamics.FieldConvergence
import RenewableSelfRevision.HistoricalDynamics.Exhaustion

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Fields
open Filter Topology MeasureTheory Real

def duration : List ℝ → ℝ → ℝ
  | [],_ => 1
  | k::ks,t => k*exp (-k*t)*(∫ s in (0:ℝ)..t, exp (k*s) * duration ks s)

theorem durationCont (ks : List ℝ) : Continuous (duration ks) := by
  induction ks with
  | nil => simp only [show duration [] = fun _ => 1 from rfl, continuous_const]
  | cons k ks ih =>
    have hc : Continuous (fun s => exp (k*s) * duration ks s) := by fun_prop
    apply Continuous.mul (show Continuous (fun t => k*exp (-k*t)) by fun_prop)
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (μ := volume) 0 x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt).continuousAt

theorem nonneg (ks : List ℝ) (h : ∀ i ∈ ks, 0 ≤ i) : 0 ≤ ks.prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.prod_cons]
    exact mul_nonneg (h k List.mem_cons_self) (ih (fun _ hx => h _ (List.mem_cons_of_mem k hx)))

theorem deadline (ks : List ℝ) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hk : ∀ k ∈ ks, k ∈ Set.Icc (0:ℝ) L) :
    exp (-L*t)*ks.prod*(t^ks.length / ks.length.factorial) ≤ duration ks t := by
  induction ks generalizing t with
  | nil =>
    simpa [duration] using exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) ht)
  | cons k ks ih =>
    obtain ⟨hp,hu⟩ := hk k List.mem_cons_self
    have hh : ∀ u ∈ ks, u ∈ Set.Icc (0:ℝ) L := fun u he => hk _ (List.mem_cons_of_mem k he)
    have hz : 0 ≤ ks.prod := nonneg ks (fun _ h => (hh _ h).1)
    have hc := durationCont ks
    have he : Continuous (simplex ks.length) := by
      simp_rw [show simplex ks.length = fun x : ℝ => x^ks.length / ks.length.factorial from
        funext (simplexVolume ks.length)]
      fun_prop
    rw [duration, List.prod_cons,List.length_cons,← simplexVolume,simplex,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht
    · exact (continuous_const.mul he).intervalIntegrable _ _
    · exact (by fun_prop : Continuous
        (fun s => k*exp (-k*t)*(exp (k*s)*duration ks s))).intervalIntegrable _ _
    intro s hs
    have hi := ih hs.1 hh
    rw [simplexVolume]
    calc
      _ = k * (exp (-L*t)*(ks.prod*(s^ks.length / ks.length.factorial))) := by ring
      _ ≤ k * (exp (-k*t+k*s+ -L*s)*(ks.prod*(s^ks.length / ks.length.factorial))) := by
          have hs0 := hs.1
          apply mul_le_mul_of_nonneg_left _ hp
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs.2)])
      _ = k * exp (-k*t) * (exp (k*s)*(exp (-L*s)*ks.prod*
          (s^ks.length / ks.length.factorial))) := by rw [exp_add,exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (exp_pos _).le) (by positivity)

theorem tangent {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) :
    -y * log y ≤ h - y - y * log h := by
  rcases hy.eq_or_lt with h0|h1
  · rw [← h0]; linarith
  have ha := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hh h1)) h1.le
  rw [log_div hh.ne' h1.ne',mul_sub y (h/y),mul_div_cancel₀ _ h1.ne'] at ha
  linarith

theorem successTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → ℝ} {h ω : ℝ} (hh : 0 < h) (hw : 0 < ω)
    (hy : ∀ᵐ x ∂μ, 0 ≤ y x) (hi : Integrable y μ) (he : ∫ x, y x ∂μ = h)
    (hl : Integrable (fun x => -y x * log (y x)) μ) :
    (∫ x, -y x * log (y x) ∂μ) / (ω*h) ≤ -log h / ω := by
  have hu := integral_mono_ae hl (((integrable_const h).sub hi).sub (hi.mul_const (log h)))
    (hy.mono (fun _ hx => tangent hh hx))
  rw [integral_sub' ((integrable_const h).sub hi) (hi.mul_const (log h)),
    integral_sub' (integrable_const h) hi,integral_mul_const,he,integral_const] at hu
  simp only [measureReal_univ_eq_one, one_smul,sub_self,zero_sub] at hu
  rw [div_le_div_iff₀ (by positivity) hw]
  nlinarith [mul_le_mul_of_nonneg_right hu hw.le]

end RenewableSelfRevision.HistoricalDynamics.Fields
