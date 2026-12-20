import RenewableSelfRevision.HistoricalFieldClosure.Semigroup
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-! A physical state and a fixed exogenous noise driver. Material jumps act only on the state. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

abbrev Lift (D E : Type*) := (ℝ × D) × E

structure Switch (D E : Type*) [MeasurableSpace D] [MeasurableSpace E] where
  move : D → ℝ → ℝ → E → E
  jump : Kernel E E
  rate : E → ℝ
  B : ℝ
  motion : Measurable (fun z : Lift D E × ℝ => move z.1.1.2 z.1.1.1 z.2 z.1.2)
  hr : Measurable rate
  start : ∀ w s x, move w s s x = x
  restart : ∀ w s u t x, s ≤ u → u ≤ t → move w u t (move w s u x) = move w s t x
  hc : ∀ w s x, Continuous (fun t => rate (move w s t x))
  bound : ∀ x, rate x ∈ Icc 0 B
  prob : IsMarkovKernel jump

namespace Switch
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] (S : Switch D E)

attribute [instance] prob

def run : Interlace (Lift D E) where
  now z := z.1.1
  advance z t := ((t,z.1.2),S.move z.1.2 z.1.1 t z.2)
  rate z := S.rate z.2
  B := S.B
  mark := Kernel.id ∥ₖ S.jump
  hn := measurable_fst.comp measurable_fst
  ha := (measurable_snd.prodMk
    (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk S.motion
  hr := S.hr.comp measurable_snd
  clock _ _ _ := rfl
  start z := by simp [S.start]
  restart z u t hs ht := by simp [S.restart _ _ _ _ _ hs ht]
  hc z := S.hc _ _ _
  bound z := S.bound _
  prob := inferInstance
  mark_time z := by
    rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod]
    exact (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)).mpr
      (Eventually.of_forall fun _ => rfl)

theorem mark_test (w : D) (s : ℝ) (x : E) {f : Lift D E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.run.mark ((s,w),x)) = ∫⁻ y, f ((s,w),y) ∂S.jump x := by
  change (∫⁻ y, f y ∂(Kernel.id ∥ₖ S.jump) ((s,w),x)) = _
  rw [Kernel.lintegral_parallelComp _ hf,Kernel.id_apply,
    lintegral_dirac' _ hf.lintegral_prod_right']

def Coincide (v w : D) (d a t : ℝ) :=
  ∀ s u x, a ≤ s → s ≤ u → u ≤ t → S.move v (s+d) (u+d) x = S.move w s u x

theorem residual {v w : D} {a s t d u : ℝ} (e : S.Coincide v w d a t)
    (hs : a ≤ s) (hu : s ≤ u) (ht : u ≤ t) (x : E) :
    S.run.R ((s+d,v),x) (u+d) = S.run.R ((s,w),x) u := by
  change exp (-(∫ r in Ioc (s+d) (u+d), S.rate (S.move v (s+d) r x))) =
    exp (-(∫ r in Ioc s u, S.rate (S.move w s r x)))
  rw [← intervalIntegral.integral_of_le (add_le_add_right hu d),
    ← intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le hu]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [e s r x hs hr.1.le (hr.2.trans ht)]

theorem probability {v w : D} {a s t d u : ℝ} (e : S.Coincide v w d a t)
    (hs : a ≤ s) (hu : s ≤ u) (ht : u ≤ t) (x : E) :
    S.run.p ((s+d,v),x) (u+d) = S.run.p ((s,w),x) u := by
  rw [Interlace.p,S.residual e hs hu ht x,Interlace.p]
  change ENNReal.ofReal (_ * S.rate (S.move v (s+d) (u+d) x)) =
    ENNReal.ofReal (_ * S.rate (S.move w s u x))
  rw [e s u x hs hu ht]

end Switch
end RenewableSelfRevision.HistoricalFieldClosure
