import RenewableSelfRevision.HistoricalFieldAudit.Bounded
import Mathlib.MeasureTheory.Measure.Sub

/-! Cancel a simultaneous subprobability before applying the weighted oscillation bound. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Set

variable {E : Type*} [MeasurableSpace E] {μ ν τ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure τ]
    {V f : E → ℝ} {a δ : ℝ}

theorem residual_bound (hm : τ ≤ μ) (hV : ∀ x, 0 ≤ V x) (hi : Integrable V μ)
    (hf : Integrable f μ) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (h : ∀ x, |f x| ≤ a * (1 + δ * V x)) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂τ)| ≤
      a * (1 - τ.real univ + δ * ∫ x, V x ∂μ) := by
  have he := Measure.sub_add_cancel_of_le hm
  have hsub : μ - τ ≤ μ := Measure.sub_le
  have hmass : (μ - τ).real univ = 1 - τ.real univ := by
    have e := measureReal_add_apply (μ₁:=μ-τ) (μ₂:=τ) (s:=univ)
    rw [he,measureReal_univ_eq_one] at e
    linarith
  have hfm := hf.mono_measure hsub
  have ev := integral_add_measure hfm (hf.mono_measure hm)
  rw [he] at ev
  rw [ev,add_sub_cancel_right]
  refine abs_integral_le_integral_abs.trans ((integral_mono hfm.abs
    (((integrable_const 1).add ((hi.mono_measure hsub).const_mul δ)).const_mul a) h).trans ?_)
  rw [integral_const_mul,integral_add' (integrable_const _) ((hi.mono_measure hsub).const_mul _),
    integral_const,integral_const_mul,smul_eq_mul,mul_one,hmass]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (integral_mono_measure hsub (Eventually.of_forall hV) hi) hd) _) ha

theorem common_bound (hm : τ ≤ μ) (hn : τ ≤ ν) (hV : ∀ x, 0 ≤ V x)
    (hi : Integrable V μ) (hj : Integrable V ν) (hf : Test f)
    (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (h : ∀ x y, |f x - f y| ≤ a * (2 + δ * (V x + V y))) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤
      a * (2 * (1 - τ.real univ) + δ * ((∫ x, V x ∂μ) + ∫ x, V x ∂ν)) := by
  let W (x) := a * (1 + δ * V x)
  let c := ⨅ x, f x + W x
  have hw (x) : 0 ≤ W x := by unfold W; have := hV x; positivity
  have hb : BddBelow (Set.range fun x => f x + W x) :=
    ⟨0,fun _ ⟨x,hx⟩ => hx ▸ add_nonneg (hf.2 x).1 (hw x)⟩
  have hc (x) : |f x - c| ≤ a * (1 + δ * V x) := by
    letI : Nonempty E := ⟨x⟩
    have h1 : c ≤ f x + W x := ciInf_le hb x
    have h2 : f x - W x ≤ c := le_ciInf fun y => by
      unfold W
      linarith [(abs_le.mp (h x y)).2]
    change |f x - c| ≤ W x
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := residual_bound hm hV hi ((hf.int μ).sub (integrable_const c)) ha hd hc
  have h₂ := residual_bound hn hV hj ((hf.int ν).sub (integrable_const c)) ha hd hc
  rw [integral_sub' (hf.int μ) (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul] at h₁
  rw [integral_sub' (hf.int ν) (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end RenewableSelfRevision.HistoricalFieldAudit
