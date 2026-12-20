import RenewableSelfRevision.HistoricalFieldAudit.Minor
import RenewableSelfRevision.Remote.Entry

/-! Conditional finite-horizon law of one phase and the product weight of a fixed schedule. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

def survive (l : ℝ → ℝ) (s t : ℝ) := exp (-(∫ u in s..t, l u))

theorem survival {l : ℝ → ℝ} (hl : Continuous l) (s t : ℝ) :
    HasDerivAt (survive l s) (-l t * survive l s t) t := by
  have he := (intervalIntegral.integral_hasDerivAt_right
    (hl.intervalIntegrable (μ:=volume) s t)
    hl.aestronglyMeasurable.stronglyMeasurableAtFilter hl.continuousAt).neg.exp
  simpa only [survive,mul_comm] using he

theorem normalized {g d : ℝ → ℝ} (hg : Continuous g) (hd : Continuous d)
    {s t : ℝ} (hst : s ≤ t) :
    let l := fun u => g u + d u
    survive l s t + (∫ u in Ioc s t, survive l s u * g u) +
      (∫ u in Ioc s t, survive l s u * d u) = 1 := by
  intro l
  have hl : Continuous l := hg.add hd
  have hr : Continuous (survive l s) :=
    continuous_iff_continuousAt.mpr fun x => (survival hl s x).continuousAt
  have h (x) : HasDerivAt (fun u => -survive l s u)
      (survive l s x * g x + survive l s x * d x) x := by
    convert (survival hl s x).neg using 1
    unfold l; ring
  have hi := hr.mul hg
  have hj := hr.mul hd
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((hi.add hj).intervalIntegrable s t)
  rw [intervalIntegral.integral_of_le hst,integral_add (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hj.integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at he
  have h1 : survive l s s = 1 := by simp [survive]
  linarith

theorem no_progress {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hp : ∀ t, 0 ≤ g t) {s t : ℝ} (hst : s ≤ t) :
    expMeasure k (Ioi (∫ u in s..t, g u)) =
      ENNReal.ofReal (survive (fun x => k*g x) s t) := by
  rw [Remote.Entry.tail hk (intervalIntegral.integral_nonneg hst (fun x _ => hp x)),
    survive,intervalIntegral.integral_const_mul]

theorem segment_product {l : ℕ} (H h : Fin l → ℝ) (tail : ℝ) :
    (∏ i, exp (-(H i)) * h i) * exp (-tail) =
      exp (-((∑ i, H i) + tail)) * ∏ i, h i := by
  rw [Finset.prod_mul_distrib,neg_add,exp_add,← Finset.sum_neg_distrib,exp_sum]
  ring

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {μ : Measure A} [SFinite μ]

/-- Joint law in the last incomplete phase, with the supplied history mass and
the no-jump probability through time t. -/
def live (μ : Measure A) (Y : A → ℝ → E) (s : A → ℝ) (R : A → ℝ → ℝ≥0∞) (t : ℝ) :=
  (μ.withDensity (fun x => (Ioi (s x)).indicator (R x) t)).map (fun x => Y x t)

theorem final_flux (Y : A → ℝ → E) (s : A → ℝ) (R : A → ℝ → ℝ≥0∞)
    (hy : Measurable (Function.uncurry Y)) (hs : Measurable s)
    (hp : ∀ x, 0 ≤ s x) (hr : Measurable (Function.uncurry R))
    (g : ℝ → E → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (T : ℝ) :
    (∫⁻ x, ∫⁻ t in Ioc (s x) T, R x t * g t (Y x t) ∂volume ∂μ) =
      ∫⁻ t in Ioc 0 T, ∫⁻ y, g t y ∂live μ Y s R t := by
  let W (x : A) (t : ℝ) := (Ioi (s x)).indicator (R x) t
  have hw : Measurable (Function.uncurry W) := by
    have e : Function.uncurry W =
        {p : A × ℝ | s p.1 < p.2}.indicator (Function.uncurry R) := by
      ext p
      simp [Function.uncurry,W,indicator]
    rw [e]
    exact hr.indicator (measurableSet_lt (hs.comp measurable_fst) measurable_snd)
  let F (x : A) (t : ℝ) := W x t * g t (Y x t)
  have hf : Measurable (Function.uncurry F) := hw.mul (hg.comp (measurable_snd.prodMk hy))
  have he (x : A) : (∫⁻ t in Ioc 0 T, F x t) = ∫⁻ t in Ioc (s x) T, R x t * g t (Y x t) := by
    have e : F x = (Ioi (s x)).indicator (fun t => R x t * g t (Y x t)) := by
      ext t
      by_cases h : s x < t <;> simp [F,W,h]
    rw [e,setLIntegral_indicator measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,max_eq_right (hp x)]
  simp_rw [← he]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [live]
  have hw' : Measurable (fun x => W x t) := hw.comp (measurable_id.prodMk measurable_const)
  have hy' : Measurable (fun x => Y x t) := hy.comp (measurable_id.prodMk measurable_const)
  have hg' : Measurable (g t) := hg.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map hg' hy']
  exact (lintegral_withDensity_eq_lintegral_mul μ hw' (hg'.comp hy')).symm

end RenewableSelfRevision.HistoricalFieldAudit
