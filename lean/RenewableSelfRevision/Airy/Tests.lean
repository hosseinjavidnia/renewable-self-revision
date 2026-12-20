import RenewableSelfRevision.Airy.Conjugate

/-! Explicit upper and lower tests. The positive lower test evolves
inside an interior interval. A small negative linear correction creates
the strict margin needed at its new zeros. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

variable {ℓ z a k c η : ℝ} (hl : 0 < ℓ) (ha' : a ≤ 1) (hk : k^3 = 2*ℓ*z)

include hl ha' hk in
theorem super_test (hc : 0 < c) (hc' : c < a₁)
    (h1 : 2 ≤ k) (h2 : 4*ℓ < k) (h3 : c ≤ k*a) :
    Super (trial ℓ z a k c 0) (drive ℓ z) a (eigenShift ℓ z a k c (ℓ+1)) := by
  have hp : 0 < k := by linarith
  have hw (x : ℝ) (hx : x ≤ a) : 0 < wave a k c 0 x := by
    rw [wave,profile,zero_mul,sub_zero]
    exact positive_right (by unfold argument; linarith [mul_nonneg hp.le (sub_nonneg.mpr hx)])
  refine ⟨fun x hx => mul_pos (envelope_pos ..) (hw x hx.2),?_,?_⟩
  · have he : 2*k^2 < z := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*ℓ by positivity)
      linarith [mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hp)]
    have ht : 0 ≤ argument a k c 0 := by simpa [argument,sub_nonneg] using h3
    have hu : argument a k c 0 + 2 ≤ 2*k := by
      unfold argument
      nlinarith
    have hf : k*(argument a k c 0+2) < drive ℓ z 0 := by
      unfold drive
      linarith [mul_le_mul_of_nonneg_left hu hp.le]
    refine mul_neg_of_pos_of_neg (envelope_pos ..) (sub_neg.mpr ?_)
    rw [wave',wave,profile,zero_mul,sub_zero,sub_zero,neg_mul,← mul_neg]
    refine (mul_le_mul_of_nonneg_left (log_deriv_bound ht) hp.le).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hf (ai_pos ht)
  · intro x hx
    rw [conjugate _ _ _ _ _ _ _ _ hk,zero_mul,zero_add]
    refine mul_neg_of_pos_of_neg (half_pos (envelope_pos ..))
      (mul_neg_of_neg_of_pos ?_ (hw x hx.2))
    nlinarith [sq_nonneg (ℓ*(1-x))]

include hl ha' hk in
theorem sub_test (hc : 0 < c) (hη : 0 < η) (hη' : ai (-c)+η*c < 0)
    (hp : 0 < k) (h3 : c+1/η < k*a) :
    Sub (trial ℓ z a k c η) (drive ℓ z) a (eigenShift ℓ z a k c (-ℓ^2-1)) := by
  have ht : 1/η < argument a k c 0 := by unfold argument; linarith
  have ht' : 0 < argument a k c 0 := lt_trans (by positivity) ht
  have hf : c < k*a := by linarith [show 0 < 1/η by positivity]
  constructor
  · refine mul_neg_of_pos_of_neg (envelope_pos ..) (sub_neg.mpr ?_)
    have hu := ai_decreasing (left_mem_Ici (a:=(0:ℝ))) ht'.le ht'.le
    rw [ai_zero] at hu
    exact hu.trans_lt (by linarith [(div_lt_iff₀ hη).mp ht])
  · refine mul_neg_of_pos_of_neg (envelope_pos ..) ?_
    simp only [wave,profile,argument,sub_self,mul_zero,zero_sub,mul_neg,sub_neg_eq_add]
    exact hη'
  · refine ⟨a-c/k,⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)),
      sub_le_self _ (by positivity)⟩,mul_pos (envelope_pos ..) ?_⟩
    have he : argument a k c (a-c/k) = 0 := by unfold argument; field_simp; ring
    simp [wave,he,profile]
  · intro x hx h
    have hw : 0 ≤ wave a k c η x := nonneg_of_mul_nonneg_right h (envelope_pos ..)
    rw [conjugate _ _ _ _ _ _ _ _ hk]
    refine mul_pos (half_pos (envelope_pos ..)) ?_
    have he : 0 < ℓ-(ℓ*(1-x))^2-2*(-ℓ^2-1) := by
      have ht₁ := mul_le_of_le_one_right hl.le (show 1-x ≤ 1 by linarith [hx.1])
      have ht₂ : 0 ≤ ℓ*(1-x) := mul_nonneg hl.le (sub_nonneg.mpr (hx.2.trans ha'))
      linarith [pow_le_pow_left₀ ht₂ ht₁ 2,sq_nonneg ℓ]
    by_cases hz : argument a k c x = 0
    · simpa [wave,profile,hz] using he
    exact add_pos_of_pos_of_nonneg (mul_pos hη (sq_pos_of_ne_zero (mul_ne_zero hp.ne' hz)))
      (mul_nonneg he.le hw)

end RenewableSelfRevision.Airy
