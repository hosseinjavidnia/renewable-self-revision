import RenewableSelfRevision.HistoricalFieldClosure.Motion

/-! Two competing marks including the terminal dispersion flag. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

structure Marks (E : Type*) [MeasurableSpace E] where
  progress : E → E
  death : E → E
  h : E → ℝ
  d : E → ℝ
  B : ℝ
  hp : Measurable progress
  hd : Measurable death
  hm : Measurable h
  dm : Measurable d
  pos : ∀ x, 0 ≤ h x
  nonneg : ∀ x, 0 ≤ d x
  bound : ∀ x, h x + d x ≤ B

namespace Marks
variable {E : Type*} [MeasurableSpace E] (M : Marks E)

def rate (x : E) := M.h x + M.d x
def ratio (x : E) := M.h x / M.rate x

theorem rate_meas : Measurable M.rate := M.hm.add M.dm
theorem ratio_meas : Measurable M.ratio := M.hm.div M.rate_meas
theorem rate_nonneg (x : E) : 0 ≤ M.rate x := add_nonneg (M.pos x) (M.nonneg x)
theorem ratio_bounds (x : E) : M.ratio x ∈ Icc 0 1 := by
  refine ⟨div_nonneg (M.pos x) (M.rate_nonneg x),?_⟩
  rcases (M.rate_nonneg x).eq_or_lt with he|he
  · simp [ratio,← he]
  exact (div_le_one he).mpr (le_add_of_nonneg_right (M.nonneg x))

def weighted (F : E → E) (hf : Measurable F) (a : E → ℝ) :=
  (Kernel.deterministic F hf).withDensity (fun x _ => ENNReal.ofReal (a x))

theorem weighted_test (F : E → E) (hf : Measurable F) {a : E → ℝ} (ha : Measurable a)
    (x : E) {f : E → ℝ≥0∞} (h : Measurable f) :
    (∫⁻ y, f y ∂weighted F hf a x) = ENNReal.ofReal (a x) * f (F x) := by
  have hm : Measurable (Function.uncurry (fun x (_ : E) => ENNReal.ofReal (a x))) :=
    ha.ennreal_ofReal.comp measurable_fst
  rw [weighted,Kernel.lintegral_withDensity _ hm _ h,lintegral_const_mul _ h,
    Kernel.lintegral_deterministic' _ h]

def mark := weighted M.progress M.hp M.ratio + weighted M.death M.hd (fun x => 1-M.ratio x)

theorem mark_test (x : E) {f : E → ℝ≥0∞} (h : Measurable f) :
    (∫⁻ y, f y ∂M.mark x) =
    ENNReal.ofReal (M.ratio x) * f (M.progress x) +
      ENNReal.ofReal (1-M.ratio x) * f (M.death x) := by
  rw [mark,Kernel.add_apply,lintegral_add_measure,
    weighted_test _ _ M.ratio_meas _ h,weighted_test _ _ (measurable_const.sub M.ratio_meas) _ h]

instance prob : IsMarkovKernel M.mark := by
  constructor
  intro x
  constructor
  have h := M.mark_test x (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [lintegral_const,one_mul,mul_one] at h
  rw [h,← ENNReal.ofReal_add (M.ratio_bounds x).1
    (sub_nonneg.mpr (M.ratio_bounds x).2),add_sub_cancel,ENNReal.ofReal_one]

theorem rate_ratio (x : E) : M.rate x * M.ratio x = M.h x := by
  rcases (M.rate_nonneg x).eq_or_lt with he|he
  · rw [← he,zero_mul]
    unfold rate at he
    linarith [M.pos x,M.nonneg x]
  rw [ratio,mul_div_cancel₀ _ he.ne']

theorem intensity (x : E) {f : E → ℝ≥0∞} (h : Measurable f) :
    ENNReal.ofReal (M.rate x) * (∫⁻ y, f y ∂M.mark x) =
    ENNReal.ofReal (M.h x) * f (M.progress x) + ENNReal.ofReal (M.d x) * f (M.death x) := by
  have he : M.rate x * (1-M.ratio x) = M.d x := by
    rw [mul_sub,mul_one,M.rate_ratio,rate,add_sub_cancel_left]
  rw [M.mark_test _ h,mul_add,← mul_assoc,← ENNReal.ofReal_mul (M.rate_nonneg x),
    M.rate_ratio,← mul_assoc,← ENNReal.ofReal_mul (M.rate_nonneg x),he]

end Marks
end RenewableSelfRevision.HistoricalFieldClosure
