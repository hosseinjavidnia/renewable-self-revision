import RenewableSelfRevision.Ensemble.Loss

open Real Set MeasureTheory Filter Topology
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

theorem tangent (κ Z z : ℝ) :
    1-exp (-(κ*Z)) ≤ 1-exp (-(κ*z))+κ*exp (-(κ*z))*(Z-z) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-(κ*Z)+κ*z)) (exp_pos (-(κ*z))).le
  rw [←exp_add,add_neg_cancel_right] at he
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- μ here is the law conditional on a successful change at a fixed
reached history. The claim concerns the mean on that particular law. -/
theorem conditional_force (κ : ℝ) (Z : Ω → ℝ)
    (hi : Integrable Z μ) (hr : Integrable (fun ω => 1-exp (-(κ*Z ω))) μ) :
    (∫ ω, 1-exp (-(κ*Z ω)) ∂μ) ≤ 1-exp (-(κ*∫ ω, Z ω ∂μ)) := by
  let z := ∫ ω, Z ω ∂μ
  let h := κ*exp (-(κ*z))
  have hs : Integrable (fun ω => Z ω-z) μ := hi.sub (integrable_const z)
  have he := integral_mono hr ((integrable_const _).add (hs.const_mul h))
    (show (fun ω => 1-exp (-(κ*Z ω))) ≤ fun ω =>
      1-exp (-(κ*z))+h*(Z ω-z) from fun ω => tangent κ (Z ω) z)
  simp only [Pi.add_apply] at he
  simpa [integral_add (integrable_const _) (hs.const_mul h),integral_const_mul,
    integral_sub hi (integrable_const z),integral_const,measureReal_univ_eq_one,z] using he

def price (c κ B D L : ℝ) := c/κ * log ((D-B)/(D-L))

theorem price_test {κ c B D L Z : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hb : B < L) (hd : L < D) :
    L ≤ ceiling B D (1-exp (-(κ*Z))) ↔ price c κ B D L ≤ c*Z := by
  have h := hb.trans hd
  rw [price,div_mul_eq_mul_div,mul_div_assoc,mul_le_mul_iff_right₀ hc,
    div_le_iff₀ hk,log_le_iff_le_exp (div_pos (sub_pos.mpr h) (sub_pos.mpr hd)),
    mul_comm Z,div_le_iff₀ (sub_pos.mpr hd),←div_le_iff₀' (exp_pos _),div_eq_mul_inv,←exp_neg]
  unfold ceiling
  constructor <;> intro <;> linarith

theorem arbitrarily_close {I : Type*} {κ c B D L : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hb : B < L) (hd : L < D) (Z : I → ℝ)
    (h : ∀ l ∈ Ioo B L, ∃ i, l ≤ ceiling B D (1-exp (-(κ*Z i))))
    {a : ℝ} (ha : a < price c κ B D L) :
    ∃ i, a < c*Z i := by
  have ht : ContinuousAt (price c κ B D) L := by
    have hh := sub_pos.mpr hd
    have he := sub_pos.mpr (hb.trans hd)
    unfold price
    fun_prop (disch := positivity)
  have he := ht.continuousWithinAt (s:=Iio L)
  obtain ⟨l,hl,hh⟩ := ((show ∀ᶠ l in 𝓝[<] L, l ∈ Ioo B L from Ioo_mem_nhdsLT hb).and
    (he.eventually (lt_mem_nhds ha))).exists
  obtain ⟨i,hi⟩ := h l hl
  exact ⟨i,hh.trans_le ((price_test hk hc hl.1 (hl.2.trans hd)).mp hi)⟩

end RenewableSelfRevision.Ensemble.Grip
