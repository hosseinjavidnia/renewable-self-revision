import RenewableSelfRevision.HistoricalFieldClosure.Sectors

/-! Splitting the first-event alternatives at a fixed absolute time. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

theorem R_cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t) :
    L.R x t = L.R x s * L.R (L.advance x s) t := by
  have hc : Continuous (L.intensity x) := L.hc x
  have e : (∫ u in Ioc s t, L.intensity (L.advance x s) u) =
      ∫ u in Ioc s t, L.intensity x u := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [intensity,L.restart _ _ _ hs hu.1.le,intensity]
  rw [R,R,R,L.clock _ _ hs,e,← Ioc_union_Ioc_eq_Ioc hs ht,
    setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))
      measurableSet_Ioc (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),neg_add,exp_add]

theorem W_cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t) :
    L.W x t = L.W x s * L.W (L.advance x s) t := by
  have hr : 0 ≤ L.R x s := (exp_pos _).le
  rw [W,L.R_cut hs ht,ENNReal.ofReal_mul hr,W,W]

theorem p_cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t) :
    L.p x t = L.W x s * L.p (L.advance x s) t := by
  have hr : 0 ≤ L.R x s := (exp_pos _).le
  rw [p,L.R_cut hs ht,mul_assoc,ENNReal.ofReal_mul hr,W,p,intensity,intensity,
    L.restart _ _ _ hs ht]

theorem silent_event (x : H) (t : ℝ) {A : Set H} (hA : MeasurableSet A) :
    L.silent t x A = L.W x t * A.indicator (fun _ => 1) (L.advance x t) := by
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ] using
    L.silent_test t x ((measurable_const (a:=(1:ℝ≥0∞))).indicator hA)

theorem silent_cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t) {A : Set H}
    (hA : MeasurableSet A) :
    L.silent t x A = L.W x s * L.silent t (L.advance x s) A := by
  rw [L.silent_event x t hA,L.W_cut hs ht,L.silent_event _ _ hA,
    L.restart _ _ _ hs ht,mul_assoc]

theorem first_cut {x : H} {s t : ℝ} (hs : L.now x ≤ s) (ht : s ≤ t)
    {f : H → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂L.first t x) = (∫⁻ y, f y ∂L.first s x) +
      L.W x s * ∫⁻ y, f y ∂L.first t (L.advance x s) := by
  let g (y : H) := ∫⁻ z, f z ∂L.mark y
  have hg : Measurable g := hf.lintegral_kernel
  have hm (w : H) : Measurable (fun u => L.p w u * g (L.advance w u)) :=
    (L.p_meas.comp (measurable_const.prodMk measurable_id)).mul
      ((hg.comp L.ha).comp (measurable_const.prodMk measurable_id))
  rw [L.first_test _ _ hf,L.first_test _ _ hf,L.first_test _ _ hf,L.clock _ _ hs,
    ← Ioc_union_Ioc_eq_Ioc hs ht,lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))),
    ← lintegral_const_mul _ (hm (L.advance x s))]
  refine congrArg (_ + ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [L.p_cut hs hu.1.le,L.restart _ _ _ hs hu.1.le,mul_assoc]

end RenewableSelfRevision.HistoricalFieldClosure.Interlace
