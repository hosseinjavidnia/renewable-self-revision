import RenewableSelfRevision.HistoricalFieldForward.Regular
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
variable {ι : Type*} [Fintype ι] {q R : ℝ → (ι → ℝ) → ℝ} {a b : ℝ} (h : Regular q R)
    (F : ℝ → (ι → ℝ) → ℂ) (hc : ∀ ξ, Continuous (fun t => F t ξ))
    (hf : ∀ t ∈ Icc a b, ∀ ξ, FT (q t) ξ = F t ξ)
    (hd : ∀ t ∈ Icc a b, ∀ ξ, HasDerivWithinAt (fun u => F u ξ) (FT (R t) ξ) (Ici t) t)
include h hc hf hd

theorem recover {t : ℝ} (ht : t ∈ Icc a b) : q t - q a = increment R a t := by
  have he (ξ : ι → ℝ) : F t ξ - F a ξ = ∫ s in Ioc a t, FT (R s) ξ := by
    let G (u : ℝ) := ∫ s in a..u, FT (R s) ξ
    have hg (u : ℝ) : HasDerivAt G (FT (R u) ξ) u :=
      intervalIntegral.integral_hasDerivAt_right ((h.time ξ).intervalIntegrable _ _)
        (h.time ξ).aestronglyMeasurable.stronglyMeasurableAtFilter (h.time ξ).continuousAt
    have hG : Continuous G := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
    have hs (u : ℝ) (hu : u ∈ Ico a t) :
        HasDerivWithinAt ((fun v => F v ξ)-G) 0 (Ici u) u := by
      simpa using (hd u ⟨hu.1,hu.2.le.trans ht.2⟩ ξ).sub (hg u).hasDerivWithinAt
    have e := constant_of_has_deriv_right_zero ((hc ξ).sub hG).continuousOn hs t
      (right_mem_Icc.mpr ht.1)
    simp only [G,intervalIntegral.integral_same,sub_zero,
      intervalIntegral.integral_of_le ht.1] at e
    linear_combination e
  have hi : Integrable (increment R a t) := (h.integral a t).integral_prod_right
  apply sub_eq_zero.mp
  apply unique (((h.density t).sub (h.density a)).sub (h.spatial a t))
    (((h.integrable t).sub (h.integrable a)).sub hi)
  intro ξ
  change FT (q t - q a - increment R a t) ξ = 0
  rw [subtract ((h.integrable t).sub (h.integrable a)) hi,subtract (h.integrable _) (h.integrable _),
    hf _ ht,hf a ⟨le_rfl,ht.1.trans ht.2⟩,h.swap,he,sub_self]

theorem pointwise {t : ℝ} (ht : t ∈ Ioo a b) (y : ι → ℝ) :
    HasDerivAt (fun s => q s y) (R t y) t := by
  have hg : Continuous (fun s => R s y) := h.cont.comp (continuous_id.prodMk continuous_const)
  have he : HasDerivAt (fun u => ∫ s in a..u, R s y) (R t y) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine (he.add_const (q a y)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  have hv := congrFun (recover h F hc hf hd (Ioo_subset_Icc_self hu)) y
  rw [intervalIntegral.integral_of_le hu.1.le]
  exact sub_eq_iff_eq_add.mp hv

end PDE

end RenewableSelfRevision.HistoricalFieldForward
