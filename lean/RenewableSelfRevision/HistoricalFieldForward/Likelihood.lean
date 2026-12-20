import RenewableSelfRevision.HistoricalFieldForward.Tilt

/-! The exact-count likelihoods sum to one, including arbitrary feedback. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Tilt
variable {H : Type*} [MeasurableSpace H] (L : Interlace H) (θ : ℝ)

variable {Q : H → Prop} {N A : H → ℝ} (h : Tracks L Q N A)
include h

theorem sector {f : H → ℝ≥0∞} (hf : Measurable f) (t : ℝ)
    (he : ∀ y, Q y → L.now y = t → f y = weight θ N A y)
    (n : ℕ) (x : H) (hx : Q x) (ht : L.now x ≤ t) :
    (∫⁻ y, f y ∂L.sector t n x) =
      weight θ N A x * (scaled L θ).sector t n x univ := by
  let R := scaled L θ
  induction n generalizing x with
  | zero =>
    simp only [Interlace.sector,Interlace.iter,Kernel.comp_id]
    rw [L.silent_test t x hf,Interlace.silent_mass,he _ (h.flow x t hx ht) (L.clock x t ht)]
    exact nojump L θ h x hx ht
  | succ n ih =>
    let g (y : H) := R.sector t n y univ
    have hg : Measurable g := (R.sector t n).measurable_coe MeasurableSet.univ
    have hl : Measurable (fun u => R.p x u * ∫⁻ z, g z ∂R.mark (R.advance x u)) :=
      (R.p_meas.comp (f:=fun u => (x,u)) (measurable_const.prodMk measurable_id)).mul
      ((hg.lintegral_kernel (κ:=R.mark)).comp
        (R.ha.comp (f:=fun u => (x,u)) (measurable_const.prodMk measurable_id)))
    rw [L.sector_succ,R.sector_succ,Kernel.lintegral_comp _ _ _ hf,
      Kernel.comp_apply' _ _ _ MeasurableSet.univ,L.first_test _ _ hf.lintegral_kernel]
    change _ = weight θ N A x * ∫⁻ y, g y ∂R.first t x
    rw [R.first_test _ _ hg,← lintegral_const_mul _ hl]
    refine lintegral_congr_ae (μ:=volume.restrict (Ioc (L.now x) t)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [← lintegral_const_mul _ hf.lintegral_kernel,← mul_assoc,
      ← lintegral_const_mul _ hg]
    refine lintegral_congr_ae (μ:=L.mark (L.advance x s)) ?_
    rcases (L.bound (L.advance x s)).1.eq_or_lt with he₀|hpos
    · have h₀ : L.intensity x s = 0 := he₀.symm
      have hR : R.intensity x s = 0 := by
        change exp θ * L.intensity x s = _
        rw [h₀,mul_zero]
      simp only [Interlace.p,h₀,hR,mul_zero, ENNReal.ofReal_zero,zero_mul]
      exact EventuallyEq.rfl
    filter_upwards [event L θ h x hx hs.1 hpos,L.mark_time (L.advance x s)] with y hy hy'
    rw [ih y hy.1 (by rw [hy',L.clock x _ hs.1.le];exact hs.2),← mul_assoc,hy.2]

theorem total {f : H → ℝ≥0∞} (hf : Measurable f) (t : ℝ)
    (he : ∀ y, Q y → L.now y = t → f y = weight θ N A y)
    (x : H) (hx : Q x) (ht : L.now x ≤ t) :
    (∫⁻ y, f y ∂L.total t x) = weight θ N A x := by
  rw [Interlace.total,Kernel.sum_apply,lintegral_sum_measure]
  refine Eq.trans (tsum_congr fun n => sector L θ h hf t he n x hx ht) ?_
  rw [ENNReal.tsum_mul_left,← Kernel.sum_apply' _ _ MeasurableSet.univ]
  exact (congrArg (weight θ N A x * ·) ((scaled L θ).total_mass t x)).trans (mul_one _)

end Tilt

end RenewableSelfRevision.HistoricalFieldForward
