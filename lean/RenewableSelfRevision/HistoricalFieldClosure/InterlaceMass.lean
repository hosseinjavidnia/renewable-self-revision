import RenewableSelfRevision.HistoricalFieldClosure.Interlace

/-! Conservative single-stage law, exposure of every exact-count sector. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit

variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

theorem R_eq {x : H} {t : ℝ} (h : L.now x ≤ t) :
    L.R x t = survive (L.intensity x) (L.now x) t := by
  rw [R,survive,intervalIntegral.integral_of_le h]

theorem silent_mass (T : ℝ) (x : H) : L.silent T x univ = L.W x T := by
  simpa only [lintegral_const,one_mul,mul_one] using
    L.silent_test T x (measurable_const (a:=(1:ℝ≥0∞)))

theorem first_mass (T : ℝ) (x : H) :
    L.first T x univ = ∫⁻ t in Ioc (L.now x) T, L.p x t := by
  simpa only [lintegral_const,one_mul,mul_one,measure_univ] using
    L.first_test T x (measurable_const (a:=(1:ℝ≥0∞)))

theorem normalized (T : ℝ) (x : H) :
    L.silent T x univ + L.first T x univ = 1 := by
  rw [L.silent_mass,L.first_mass]
  by_cases ht : L.now x ≤ T
  · have hc : Continuous (L.intensity x) := L.hc x
    have hc' : Continuous (survive (L.intensity x) (L.now x)) :=
      continuous_iff_continuousAt.mpr fun t => (survival hc _ t).continuousAt
    have e := HistoricalFieldAudit.normalized hc (continuous_const (y:=(0:ℝ))) ht
    simp only [add_zero,mul_zero,integral_zero] at e
    have hp : (∫⁻ t in Ioc (L.now x) T, L.p x t) =
        ENNReal.ofReal (∫ t in Ioc (L.now x) T,
          survive (L.intensity x) (L.now x) t * L.intensity x t) := by
      have hh : IntegrableOn (fun t => survive (L.intensity x) (L.now x) t * L.intensity x t)
          (Ioc (L.now x) T) := (hc'.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall fun t =>
        mul_nonneg (exp_pos _).le (L.bound _).1)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
      rw [p,L.R_eq hs.1.le]
    have hr : 0 ≤ survive (L.intensity x) (L.now x) T := (exp_pos _).le
    have hi : 0 ≤ ∫ t in Ioc (L.now x) T,
        survive (L.intensity x) (L.now x) t * L.intensity x t :=
      integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (L.bound _).1)
    rw [W,L.R_eq ht,hp,← ENNReal.ofReal_add hr hi,e,ENNReal.ofReal_one]
  · simp [W,R,Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht))]

theorem first_bound {x : H} {a T : ℝ} (ha : a ≤ L.now x) (ht : L.now x ≤ T) :
    L.first T x univ ≤ ENNReal.ofReal (1-exp (-(L.B*(T-a)))) := by
  have hb : 0 ≤ L.B := (L.bound x).1.trans (L.bound x).2
  have hc : Continuous (L.intensity x) := L.hc x
  have hi := intervalIntegral.integral_mono_on (μ:=volume) ht
    (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun s _ => (L.bound (L.advance x s)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have he : exp (-(L.B*(T-a))) ≤ L.R x T := by
    rw [L.R_eq ht,survive,exp_le_exp,neg_le_neg_iff]
    exact hi.trans (by rw [mul_comm L.B]; gcongr)
  have h0 := L.normalized T x
  rw [L.silent_mass,W] at h0
  have hh : 0 ≤ 1 - exp (-(L.B*(T-a))) := sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hb (sub_nonneg.mpr (ha.trans ht)))))
  apply (ENNReal.add_le_add_iff_left (show ENNReal.ofReal (exp (-(L.B*(T-a)))) ≠ ⊤ from ENNReal.ofReal_ne_top)).mp
  rw [← ENNReal.ofReal_add (exp_pos _).le hh,add_sub_cancel,ENNReal.ofReal_one]
  exact (add_le_add_right (ENNReal.ofReal_le_ofReal he) _).trans_eq h0

theorem first_dominated (T : ℝ) (x : H) {f g : H → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g)
    (h : ∀ y, L.now y ∈ Ioc (L.now x) T → f y ≤ g y) :
    (∫⁻ y, f y ∂L.first T x) ≤ ∫⁻ y, g y ∂L.first T x := by
  rw [L.first_test T x hf,L.first_test T x hg]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  filter_upwards [L.mark_time (L.advance x t)] with y hy
  exact h y (by rwa [hy,L.clock _ _ ht.1.le])

end RenewableSelfRevision.HistoricalFieldClosure.Interlace
