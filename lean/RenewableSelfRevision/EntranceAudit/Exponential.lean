import RenewableSelfRevision.EntranceAudit.Success
import RenewableSelfRevision.HistoricalDynamics.Delay
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Kernel

def timeLaw : Measure ℝ := volume.restrict (Ioi 0)
instance : SFinite timeLaw := by unfold timeLaw; infer_instance

def density (l t : ℝ) := l * Real.exp (-l*t)

variable {ν : Measure ℝ} [SFinite ν] {l : ℝ}

theorem integrable (hl : 0 < l) : Integrable (density l) timeLaw :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0).const_mul l

theorem unit (hl : 0 < l) : (∫ t, density l t ∂timeLaw) = 1 := by
  simp only [timeLaw,density,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hl)]
  simp [hl.ne']

theorem tail (hl : 0 < l) {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    (∫ t, density l t*(if s ≤ t then a else 0) ∂timeLaw) = discount l s*a := by
  have he (t : ℝ) : density l t*(if s ≤ t then a else 0) =
      (Ici s).indicator (density l) t*a := by
    by_cases h : s ≤ t <;> simp [h,indicator,mem_Ici]
  simp_rw [he]
  have hh : timeLaw.restrict (Ici s) = volume.restrict (Ioi s) := by
    rw [timeLaw,Measure.restrict_restrict measurableSet_Ici]
    rcases hs.eq_or_lt with rfl|hs
    · rw [inter_eq_right.mpr Ioi_subset_Ici_self]
    rw [inter_eq_left.mpr (Ici_subset_Ioi.mpr hs),←restrict_Ioi_eq_restrict_Ici]
  rw [integral_mul_const,integral_indicator measurableSet_Ici,hh]
  simp only [density,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hl),discount]
  field_simp

theorem bilinear (hl : 0 < l) (hn : ∀ᵐ s ∂ν, 0 ≤ s)
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun s => discount l s * f s) ν) :
    Integrable (Function.uncurry (fun t s => density l t*(if s ≤ t then f s else 0)))
      (timeLaw.prod ν) := by
  apply (integrable_prod_iff' (by
    apply Measurable.aestronglyMeasurable
    exact (measurable_const.mul (measurable_const.mul measurable_fst).exp).mul
      ((hf.comp measurable_snd).ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const))).mpr
  constructor
  · filter_upwards with s
    have hh := ((integrable hl).mul_const (f s)).indicator (measurableSet_Ici (a:=s))
    refine hh.congr ?_
    filter_upwards with t
    by_cases ht : s ≤ t <;> simp [Function.uncurry,indicator,mem_Ici,ht]
  refine hi.norm.congr ?_
  filter_upwards [hn] with s hs
  have he (t : ℝ) : ‖density l t * (if s ≤ t then f s else 0)‖ =
      density l t * (if s ≤ t then ‖f s‖ else 0) := by
    have hh : 0 < density l t := mul_pos hl (Real.exp_pos _)
    split <;> simp [norm_mul,Real.norm_of_nonneg hh.le]
  simp only [Function.uncurry,he,tail hl hs,norm_mul,Real.norm_of_nonneg
    (show 0 ≤ discount l s from (Real.exp_pos _).le)]

def untilTime (ν : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in Iic t, f s ∂ν

theorem convolution (hl : 0 < l) (hn : ∀ᵐ s ∂ν, 0 ≤ s)
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun s => discount l s * f s) ν) :
    Integrable (fun t => density l t * untilTime ν f t) timeLaw ∧
    (∫ t, density l t * untilTime ν f t ∂timeLaw) = ∫ s, discount l s * f s ∂ν := by
  have hh := bilinear hl hn hf hi
  have he (t : ℝ) : density l t * untilTime ν f t =
      ∫ s, density l t*(if s ≤ t then f s else 0) ∂ν := by
    rw [untilTime,← integral_indicator measurableSet_Iic,integral_const_mul]
    rfl
  simp_rw [he]
  exact ⟨hh.integral_prod_left, (integral_integral_swap hh).trans
    (integral_congr_ae (hn.mono fun _ hs => tail hl hs _))⟩
end Kernel
end RenewableSelfRevision.EntranceAudit
