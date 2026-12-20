import RenewableSelfRevision.HistoricalFieldForward.Counter

/-! Locating the occupation functional on the product sigma algebra
by countable right approximations. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Exposure
open HistoricalFieldPaths HistoricalFieldClosure.Stopping
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ)

def read (p : ℝ → E) (s : ℝ) :=
  limsup (fun n => f (p (upper n s))) atTop

def cost (t : ℝ) (p : ℝ → E) := ∫ u in Ioc 0 t, read f p u

theorem meas (hc : Continuous f) : Measurable (Function.uncurry (read f)) := by
  let G (n : ℕ) (p : (ℝ → E) × ℝ) := f (p.1 (upper n p.2))
  have hm (n) : Measurable (G n) := by
    have hu : Measurable (index n) :=
      (show Monotone (index n) from fun _ _ h =>
        Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity))).measurable
    exact hc.measurable.comp (Sample.counted (f:=fun p : ℝ → E => fun i => p (atGrid n i))
      (fun _ => measurable_pi_apply _) measurable_fst (hu.comp measurable_snd))
  exact Measurable.limsup hm

theorem cost_meas (hc : Continuous f) (t : ℝ) : Measurable (cost f t) :=
  (meas f hc).stronglyMeasurable.integral_prod_right.measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem agree (hc : Continuous f) (p : ℝ → E)
    (hp : ∀ s ≥ 0, ContinuousWithinAt p (Ici s) s) (t : ℝ) :
    cost f t (fun u => p (Sample.cutoff t u)) = ∫ s in Ioc 0 t, f (p s) := by
  rw [cost,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have he : Tendsto (fun n => upper n s) atTop (𝓝[≥] s) := by
    simpa using upper_right hs.1.le 0
  refine Tendsto.limsup_eq ?_
  refine ((hc.continuousAt.tendsto.comp (hp s hs.1.le).tendsto).comp he).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2,
    (tendsto_nhdsWithin_iff.mp he).1.eventually (gt_mem_nhds hs.2)] with n hn hn'
  simp only [Function.comp_apply,Sample.cutoff,min_eq_left (le_of_lt hn'),
    max_eq_right (hs.1.le.trans hn)]

theorem path_meas (hc : Continuous f) (p : ℝ → E)
    (hp : ∀ s ≥ 0, ContinuousWithinAt p (Ici s) s)
    (t : ℝ) : AEStronglyMeasurable (fun u => f (p u)) (volume.restrict (Ioc 0 t)) := by
  have hm : Measurable (read f p) := (meas f hc).comp
    (f:=fun u => (p,u)) (measurable_const.prodMk measurable_id)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have he : Tendsto (fun n => upper n u) atTop (𝓝[≥] u) := by
    simpa using upper_right hu.1.le 0
  exact ((hc.continuousAt.tendsto.comp (hp _ hu.1.le).tendsto).comp he).limsup_eq

end Exposure

end RenewableSelfRevision.HistoricalFieldForward
