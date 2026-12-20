import RenewableSelfRevision.Airy.Integer

/-! Certified rational enclosure. The six integer inequalities include
absolute tail allowances and are decided by kernel reduction. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Set Real

theorem beta_bracket : 72901113/100000000 < beta ∧ beta < 72901114/100000000 := by
  have hu := checked 0 10 1 28 37048416255 37048416292 100
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hv := checked 1 10 1 28 50820096696 50820096722 100
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hu hv
  have he : ai 10 ≤ 1 := (ai_decreasing (left_mem_Ici (a:=(0:ℝ))) (by norm_num)
    (by norm_num)).trans_eq ai_zero
  have hf := ai_pos (show (0:ℝ) ≤ 10 by norm_num)
  have hp := V_pos (show (0:ℝ) < 10 by norm_num)
  unfold ai U V at he hf
  unfold V at hp
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith

theorem lower_sign : 0 < ai (-(23381074/10000000)) := by
  have hu := checked 0 (-23381074) 10000000 10 (-369103540) (-369103539) 1000000000
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hv := checked 1 (-23381074) 10000000 10 (-506307166) (-506307165) 1000000000
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  unfold ai U V
  norm_num at hu hv ⊢
  linarith [mul_le_mul_of_nonpos_right beta_bracket.1.le
    (hv.2.le.trans (by norm_num))]

theorem upper_sign : ai (-(23381075/10000000)) < 0 := by
  have hu := checked 0 (-23381075) 10000000 10 (-369103635) (-369103634) 1000000000
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hv := checked 1 (-23381075) 10000000 10 (-506307026) (-506307025) 1000000000
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  unfold ai U V
  norm_num at hu hv ⊢
  linarith [mul_le_mul_of_nonpos_right beta_bracket.2.le
    (hv.2.le.trans (by norm_num))]

theorem bracket : 23381074/10000000 < a₁ ∧ a₁ < 23381075/10000000 := by
  constructor
  · by_contra! h
    let r : ℝ := 23381074/10000000
    have hr : r < 234/100 := by unfold r; norm_num
    have hp : 0 < r := by unfold r; norm_num
    have he : U (-r)/V (-r) < beta := by
      rw [div_lt_iff_of_neg (V_negative hp hr.le)]
      exact sub_pos.mp (show 0 < U (-r) - beta * V (-r) from lower_sign)
    have hu : U (-a₁)/V (-a₁) < beta := lt_of_le_of_lt
      (negative_ratio.antitoneOn ⟨neg_lt_neg hr,neg_neg_of_pos hp⟩
        ⟨neg_lt_neg (lt_of_le_of_lt h hr),neg_neg_of_pos root_pos⟩
        (neg_le_neg h)) he
    rw [div_lt_iff_of_neg (V_negative root_pos (h.trans hr.le))] at hu
    exact (sub_pos.mpr hu).ne' first_zero
  · by_contra! h
    rcases h.eq_or_lt with he|he
    · have hh := upper_sign
      rw [he,first_zero] at hh
      exact lt_irrefl _ hh
    exact upper_sign.not_ge (positive_right (neg_lt_neg he)).le

theorem decimal_round : |a₁ - 2338107/1000000| < 1/(2*1000000) := by
  rw [abs_lt]
  constructor <;> linarith [bracket.1,bracket.2]

end RenewableSelfRevision.Airy
