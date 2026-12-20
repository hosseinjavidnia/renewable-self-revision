import RenewableSelfRevision.HistoricalFieldForward.Likelihood

/-! Advancing a tape adds exactly the integrated instantaneous rate, and
changing its terminal point has no effect on that integral. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Charge
open HistoricalFieldPaths
variable {E D : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace D] (S : System D E) (hc : Continuous S.base.rate)

def cost (x : Memory E) := ∫ u in Ioc 0 x.1.1, S.base.rate (Tape.read x u)

include hc in
theorem int (x : Memory E) (t : ℝ) :
    IntegrableOn (fun u => S.base.rate (Tape.read x u)) (Ioc 0 t) := by
  refine Integrable.of_bound (Exposure.path_meas _ hc _ (fun u _ => Tape.right x u) t)
    S.base.B (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (S.base.bound _).1]
  exact (S.base.bound _).2

omit [BorelSpace E] in
theorem earlier (x : Memory E) (w : D) {s t : ℝ} (hs : x.1.1 = s) (_ht : s ≤ t)
    {u : ℝ} (hu : u < t) :
    Tape.read (S.write w s t x) u =
      if u < s then Tape.read x u else S.base.move w s u x.1.2 := by
  by_cases h : u < s
  · simp [Tape.read,System.write,Tape.record,hs,h,hu,not_le.mpr h]
  simp [Tape.read,System.write,Tape.record,hs,h,hu,le_of_not_gt h]

include hc in
theorem add (x : Memory E) (w : D) {s t : ℝ} (hs : x.1.1 = s) (hs' : 0 ≤ s)
    (ht : s ≤ t) :
    cost S (S.write w s t x) = cost S x +
      ∫ u in Ioc s t, S.base.rate (S.base.move w s u x.1.2) := by
  let y := S.write w s t x
  have he : y.1.1 = t := by simp [y,System.write,hs]
  change cost S y = _
  unfold cost
  rw [he,hs,← Ioc_union_Ioc_eq_Ioc hs' ht,
    setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))
      measurableSet_Ioc (int S hc y s) ((int S hc y t).mono_set (Ioc_subset_Ioc_left hs'))]
  congr 1
  · rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact congrArg S.base.rate ((earlier S x w hs ht (hu.2.trans_le ht)).trans (if_pos hu.2))
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact congrArg S.base.rate ((earlier S x w hs ht hu.2).trans (if_neg (not_lt.mpr hu.1.le)))

omit [BorelSpace E] in
theorem same (x : Memory E) (y : E) :
    cost S ((x.1.1,y),x.2) = cost S x := by
  unfold cost
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [Tape.read,if_pos hu.2]

end Charge

end RenewableSelfRevision.HistoricalFieldForward
