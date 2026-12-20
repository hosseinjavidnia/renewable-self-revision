import RenewableSelfRevision.Predictor.Coins

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory

variable {E A Y : Type*} [Fintype E] [Fintype A] [Nonempty A] [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {V : E → A → ℝ} {w : Y → E → ℝ}

def conditionalPay (w : Y → E → ℝ) (V : E → A → ℝ) (a : A) (y : Y) :=
  ∑ e, w y e * V e a

def best (u : A → ℝ) := Finset.univ.sup' univ_nonempty u

def afterReport (w : Y → E → ℝ) (V : E → A → ℝ) (y : Y) :=
  best (fun a => conditionalPay w V a y)

omit [Fintype A] [Nonempty A] in
theorem pay_measurable (hw : ∀ e, Measurable (fun y => w y e)) (V : E → A → ℝ) (a : A) :
    Measurable (conditionalPay w V a) :=
  Finset.measurable_sum _ fun e _ => (hw e).mul_const _

omit [Fintype A] [Nonempty A] [MeasurableSpace Y] in
theorem pay_bounds (hw : ∀ y, Law (w y)) (hv : ∀ e a, V e a ∈ Icc (0:ℝ) 1) (a : A) (y : Y) :
    conditionalPay w V a y ∈ Icc (0:ℝ) 1 :=
  expectation_bounds (hw y) (fun e => hv e a)

theorem report_integrable (hw : ∀ e, Measurable (fun y => w y e)) (hl : ∀ y, Law (w y))
    (hv : ∀ e a, V e a ∈ Icc (0:ℝ) 1) : Integrable (afterReport w V) μ := by
  have hm : Measurable (afterReport w V) := by
    have hh := Finset.measurable_sup' univ_nonempty
      (f:=conditionalPay w V) (fun a _ => pay_measurable hw _ a)
    simpa only [show univ.sup' univ_nonempty (conditionalPay w V) = afterReport w V by
      ext y;rw [Finset.sup'_apply];rfl] using hh
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (fun a => conditionalPay w V a y)
  rw [Real.norm_eq_abs,afterReport,best,hi,abs_of_nonneg (pay_bounds hl hv i y).1]
  exact (pay_bounds hl hv i y).2

def priorPay (V : E → A → ℝ) (p : E → ℝ) (a : A) := ∑ e, p e * V e a

omit [Fintype A] [Nonempty A] in
theorem integrated_pay {p : E → ℝ} (hw : ∀ e, Measurable (fun y => w y e))
    (hl : ∀ y, Law (w y)) (hp : ∀ e, (∫ y, w y e ∂μ) = p e) (V : E → A → ℝ) (a : A) :
    Integrable (conditionalPay w V a) μ ∧ (∫ y, conditionalPay w V a y ∂μ) = priorPay V p a := by
  have hi (e : E) : Integrable (fun y => w y e) μ := by
    refine Integrable.of_bound (hw e).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg ((hl y).nn _)]
    exact (single_le_sum (f:=w y) (fun _ _ => (hl y).nn _) (mem_univ e)).trans_eq (hl y).sum
  constructor
  · exact integrable_finset_sum _ (fun e _ => (hi e).mul_const _)
  unfold conditionalPay
  rw [integral_finset_sum (f:=fun e y => w y e*V e a) _ (fun e _ => (hi e).mul_const _)]
  simp only [priorPay,integral_mul_const,hp]

theorem information_value {p : E → ℝ} (hw : ∀ e, Measurable (fun y => w y e))
    (hl : ∀ y, Law (w y)) (hp : ∀ e, (∫ y, w y e ∂μ) = p e)
    (hv : ∀ e a, V e a ∈ Icc (0:ℝ) 1) :
    best (priorPay V p) ≤ (∫ y, afterReport w V y ∂μ) ∧
    ∀ a, best (priorPay V p) = priorPay V p a →
      (best (priorPay V p) < (∫ y, afterReport w V y ∂μ) ↔
        0 < μ {y | ∃ b, conditionalPay w V a y < conditionalPay w V b y}) := by
  have hi := report_integrable (μ:=μ) hw hl hv
  have hh (a : A) (y : Y) : conditionalPay w V a y ≤ afterReport w V y :=
    le_sup' (fun a => conditionalPay w V a y) (mem_univ a)
  constructor
  · obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty (priorPay V p)
    rw [best,ha,←(integrated_pay hw hl hp V a).2]
    exact integral_mono (integrated_pay hw hl hp V a).1 hi (hh a)
  intro a ha
  have hs : Function.support (afterReport w V - conditionalPay w V a) =
      {y | ∃ b, conditionalPay w V a y < conditionalPay w V b y} := by
    ext y
    simp only [Function.mem_support,Pi.sub_apply,mem_setOf_eq,sub_ne_zero]
    constructor
    · intro he
      obtain ⟨b,_,hb⟩ := exists_mem_eq_sup' univ_nonempty (fun a => conditionalPay w V a y)
      exact ⟨b,(lt_of_le_of_ne (hh a y) (Ne.symm he)).trans_eq hb⟩
    rintro ⟨b,hb⟩
    exact (hb.trans_le (hh b y)).ne'
  rw [ha,←(integrated_pay hw hl hp V a).2,←sub_pos,←integral_sub' hi
    (integrated_pay hw hl hp V a).1,integral_pos_iff_support_of_nonneg (f:=afterReport w V - conditionalPay w V a)
      (fun y => sub_nonneg.mpr (hh a y)) (hi.sub (integrated_pay hw hl hp V a).1),hs]

end RenewableSelfRevision.Predictor

