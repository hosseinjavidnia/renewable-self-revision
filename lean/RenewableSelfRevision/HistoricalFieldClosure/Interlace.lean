import RenewableSelfRevision.HistoricalFieldClosure.Signal
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod

/-! Conditional on the entire primitive field noise, each no-jump trajectory is deterministic.
The state may retain the past, absolute time and the fixed driving path. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

structure Interlace (H : Type*) [MeasurableSpace H] where
  now : H → ℝ
  advance : H → ℝ → H
  rate : H → ℝ
  B : ℝ
  mark : Kernel H H
  hn : Measurable now
  ha : Measurable (Function.uncurry advance)
  hr : Measurable rate
  clock : ∀ x t, now x ≤ t → now (advance x t) = t
  start : ∀ x, advance x (now x) = x
  restart : ∀ x s t, now x ≤ s → s ≤ t → advance (advance x s) t = advance x t
  hc : ∀ x, Continuous (fun t => rate (advance x t))
  bound : ∀ x, rate x ∈ Icc 0 B
  prob : IsMarkovKernel mark
  mark_time : ∀ x, ∀ᵐ y ∂mark x, now y = now x

namespace Interlace
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)
attribute [instance] prob

def intensity (x : H) (t : ℝ) := L.rate (L.advance x t)
def R (x : H) (t : ℝ) := exp (-(∫ u in Ioc (L.now x) t, L.intensity x u))
def W (x : H) (t : ℝ) := ENNReal.ofReal (L.R x t)
def p (x : H) (t : ℝ) := ENNReal.ofReal (L.R x t * L.intensity x t)
def wait (T : ℝ) (x : H) (t : ℝ) := (Ioc (L.now x) T).indicator (L.p x) t

theorem advance_meas (t : ℝ) : Measurable (fun x => L.advance x t) :=
  L.ha.comp (measurable_id.prodMk measurable_const)

theorem intensity_meas : Measurable (Function.uncurry L.intensity) := L.hr.comp L.ha

theorem R_meas : Measurable (Function.uncurry L.R) := by
  let A := {z : (H × ℝ) × ℝ | L.now z.1.1 < z.2 ∧ z.2 ≤ z.1.2}
  have hm : MeasurableSet A := (measurableSet_lt
    (L.hn.comp (measurable_fst.comp measurable_fst)) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  let f (z : (H × ℝ) × ℝ) := L.intensity z.1.1 z.2
  have hf : Measurable f := L.intensity_meas.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he (x : H × ℝ) : (∫ t, A.indicator f (x,t)) =
      ∫ u in Ioc (L.now x.1) x.2, L.intensity x.1 u := by
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun _ => rfl)
  have hi : Measurable (fun x : H × ℝ => ∫ t, A.indicator f (x,t)) :=
    (hf.indicator hm).stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [he] at hi
  exact hi.neg.exp

theorem p_meas : Measurable (Function.uncurry L.p) :=
  (L.R_meas.mul L.intensity_meas).ennreal_ofReal

theorem wait_meas (T : ℝ) : Measurable (Function.uncurry (L.wait T)) := by
  let A := {z : H × ℝ | L.now z.1 < z.2 ∧ z.2 ≤ T}
  have hm : MeasurableSet A := (measurableSet_lt
    (L.hn.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  exact L.p_meas.indicator hm

def silent (T : ℝ) : Kernel H H :=
  (Kernel.deterministic _ (L.advance_meas T)).withDensity (fun x _ => L.W x T)

def before_mark (T : ℝ) : Kernel H H :=
  (Kernel.deterministic (Function.uncurry L.advance) L.ha) ∘ₖ
    (Kernel.id ×ₖ ((Kernel.const H (volume : Measure ℝ)).withDensity (L.wait T)))

def first (T : ℝ) : Kernel H H := L.mark ∘ₖ L.before_mark T

theorem silent_test (T : ℝ) (x : H) {f : H → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂L.silent T x) = L.W x T * f (L.advance x T) := by
  have hm : Measurable (fun x => L.W x T) :=
    (L.R_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hh : Measurable (Function.uncurry (fun x (_ : H) => L.W x T)) :=
    hm.comp measurable_fst
  rw [silent,Kernel.lintegral_withDensity _ hh _ hf,lintegral_const_mul _ hf,
    Kernel.lintegral_deterministic' _ hf]

instance finite_wait (T : ℝ) : IsSFiniteKernel
    ((Kernel.const H (volume : Measure ℝ)).withDensity (L.wait T)) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x t
  by_cases ht : t ∈ Ioc (L.now x) T <;> simp [wait,ht,p]

theorem first_test (T : ℝ) (x : H) {f : H → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂L.first T x) = ∫⁻ t in Ioc (L.now x) T,
      L.p x t * ∫⁻ z, f z ∂L.mark (L.advance x t) := by
  let g (y : H) := ∫⁻ z, f z ∂L.mark y
  have hg : Measurable g := hf.lintegral_kernel
  have hga : Measurable (fun z => g (Function.uncurry L.advance z)) := hg.comp L.ha
  have hgx : Measurable (fun t => g (Function.uncurry L.advance (x,t))) :=
    hga.comp (measurable_const.prodMk measurable_id)
  rw [first,Kernel.lintegral_comp _ _ _ hf]
  change (∫⁻ y, g y ∂L.before_mark T x) = _
  rw [before_mark,Kernel.lintegral_comp _ _ _ hg]
  simp_rw [Kernel.lintegral_deterministic' _ hg]
  rw [Kernel.lintegral_prod _ _ _ hga,Kernel.id_apply,lintegral_dirac' _
    (hga.lintegral_prod_right'),Kernel.lintegral_withDensity _ (L.wait_meas T) _
      hgx,Kernel.const_apply]
  rw [← lintegral_indicator measurableSet_Ioc]
  exact lintegral_congr_ae (Eventually.of_forall fun t => by
    by_cases ht : t ∈ Ioc (L.now x) T <;> simp [wait,ht,g,Function.uncurry])

end Interlace
end RenewableSelfRevision.HistoricalFieldClosure
