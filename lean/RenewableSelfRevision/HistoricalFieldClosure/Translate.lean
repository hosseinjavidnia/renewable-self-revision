import RenewableSelfRevision.HistoricalFieldClosure.Switch

/-! Covariance of every finite jump-count sector, including the zero-event sector. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Switch
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] (S : Switch D E)

variable {v w : D} {a s t d : ℝ} {f g : Lift D E → ℝ≥0∞}

theorem first_translate (e : S.Coincide v w d a t)
    (hs : a ≤ s) (x : E) (hf : Measurable f) (hg : Measurable g)
    (ef : ∀ u, s ≤ u → u ≤ t → ∀ y, f ((u+d,v),y) = g ((u,w),y)) :
    (∫⁻ y, f y ∂S.run.first (t+d) ((s+d,v),x)) =
      ∫⁻ y, g y ∂S.run.first t ((s,w),x) := by
  let z : Lift D E := ((s+d,v),x)
  have hm : Measurable (fun u => S.run.p z u * ∫⁻ y, f y ∂S.run.mark (S.run.advance z u)) :=
    (S.run.p_meas.comp (measurable_const.prodMk measurable_id)).mul
      ((hf.lintegral_kernel.comp S.run.ha).comp (measurable_const.prodMk measurable_id))
  have h := (measurePreserving_add_right (volume : Measure ℝ) d).restrict_preimage
    (measurableSet_Ioc (a:=s+d) (b:=t+d))
  rw [preimage_add_const_Ioc,add_sub_cancel_right,add_sub_cancel_right] at h
  rw [S.run.first_test _ _ hf,S.run.first_test _ _ hg]
  refine Eq.trans (h.lintegral_comp hm).symm ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  dsimp only [z]
  rw [S.probability e hs hu.1.le hu.2 x]
  change _ * (∫⁻ y, f y ∂S.run.mark ((u+d,v),S.move v (s+d) (u+d) x)) =
    _ * (∫⁻ y, g y ∂S.run.mark ((u,w),S.move w s u x))
  rw [e _ _ _ hs hu.1.le hu.2,S.mark_test _ _ _ hf,S.mark_test _ _ _ hg]
  simp_rw [ef u hu.1.le hu.2]

theorem sector_translate (e : S.Coincide v w d a t) (hs : a ≤ s) (ht : s ≤ t) (x : E)
    (hf : Measurable f) (hg : Measurable g)
    (ef : ∀ y, f ((t+d,v),y) = g ((t,w),y)) (n : ℕ) :
    (∫⁻ y, f y ∂S.run.sector (t+d) n ((s+d,v),x)) =
      ∫⁻ y, g y ∂S.run.sector t n ((s,w),x) := by
  induction n generalizing s x with
  | zero =>
    simp only [Interlace.sector,Interlace.iter,Kernel.comp_id]
    rw [S.run.silent_test _ _ hf,S.run.silent_test _ _ hg,
      Interlace.W,S.residual e hs ht le_rfl x,Interlace.W]
    change _ * f ((t+d,v),S.move v (s+d) (t+d) x) = _ * g ((t,w),S.move w s t x)
    rw [e _ _ _ hs ht le_rfl,ef]
  | succ n ih =>
    rw [S.run.sector_succ,S.run.sector_succ,Kernel.lintegral_comp _ _ _ hf,
      Kernel.lintegral_comp _ _ _ hg]
    exact S.first_translate e hs x hf.lintegral_kernel hg.lintegral_kernel
      (fun _ hu hu' y => ih (hs.trans hu) hu' y)

theorem translate (e : S.Coincide v w d a t) (hs : a ≤ s) (ht : s ≤ t) (x : E)
    (hf : Measurable f) (hg : Measurable g)
    (ef : ∀ y, f ((t+d,v),y) = g ((t,w),y)) :
    (∫⁻ y, f y ∂S.run.total (t+d) ((s+d,v),x)) =
      ∫⁻ y, g y ∂S.run.total t ((s,w),x) := by
  rw [Interlace.total,Interlace.total,Kernel.sum_apply,Kernel.sum_apply,
    lintegral_sum_measure,lintegral_sum_measure]
  exact tsum_congr (S.sector_translate e hs ht x hf hg ef)

end Switch
end RenewableSelfRevision.HistoricalFieldClosure
