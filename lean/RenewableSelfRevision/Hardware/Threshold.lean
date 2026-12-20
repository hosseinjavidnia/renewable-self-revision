import RenewableSelfRevision.Hardware.Eight

open Set Real Filter Topology
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- This covers basal channels, matched eight-channel motifs,
and the weighted case with t = W p⁸. -/
structure Scale (t P : ℕ → ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  prob : ∀ᶠ n in atTop, P n ∈ Icc (0:ℝ) 1
  lo : ∀ᶠ n in atTop, 1-exp (-(a*t n)) ≤ P n
  hi : ∀ᶠ n in atTop, P n ≤ b*t n

namespace Scale

variable {t P : ℕ → ℝ} {a b k : ℝ}

theorem sparse (s : Scale t P a b) (h : Tendsto t atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 0) := by
  refine squeeze_zero' (s.prob.mono fun _ h => h.1) s.hi ?_
  simpa using h.const_mul b

theorem critical (s : Scale t P a b) (hk : 0 < k) (h : ∀ᶠ n in atTop, k ≤ t n) :
    0 < liminf P atTop := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos s.pos hk)))
  apply hp.trans_le
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le (a := 1) (s.prob.mono fun _ hh => hh.2)).isCoboundedUnder_ge
  filter_upwards [h,s.lo] with n hn hl
  exact le_trans (sub_le_sub_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hn s.pos.le))) _) hl

theorem dense (s : Scale t P a b) (h : Tendsto t atTop atTop) :
    Tendsto P atTop (𝓝 1) := by
  have h0 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.const_mul_atTop s.pos))
  have he : Tendsto (fun n => 1-exp (-(a*t n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using h0.const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds s.lo
    (s.prob.mono fun _ h => h.2)

theorem elementary {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    1-exp (-(n*x)) ≤ 1 - (1-x)^n ∧ 1-(1-x)^n ≤ n*x := by
  constructor
  · have hh := pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
      (show 1-x ≤ exp (-x) by linarith [add_one_le_exp (-x)]) n
    rw [← exp_nat_mul,mul_neg] at hh
    linarith
  have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith [hx.2]) n
  rw [← sub_eq_add_neg] at hh
  linarith

theorem copy (p : ℕ → ℝ) (h : ∀ᶠ n in atTop, p n ∈ Icc (0:ℝ) 1) :
    Scale (fun n => n*p n) (fun n => 1-(1-p n)^n) 1 1 := by
  refine ⟨one_pos,?_,?_,?_⟩
  · filter_upwards [h] with n hn
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hn.2) (sub_le_self 1 hn.1)),
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr hn.2) _)⟩
  · filter_upwards [h] with n hn
    simpa using (elementary hn n).1
  filter_upwards [h] with n hn
  simpa using (elementary hn n).2

theorem exponent {j : ℕ} (hj : 0 < j) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (n:ℝ)*(c*(n:ℝ)^(-(1/(j:ℝ))))^j = c^j := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (0:ℝ) < j := by exact_mod_cast hj
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,
    show -(1/(j:ℝ))*j = -1 by field_simp,Real.rpow_neg_one]
  field_simp


theorem motif (p : ℕ → ℝ) (P : ℕ → ℝ) {a b d r α : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hα : 0 < α) (h : ∀ᶠ n in atTop, P n ∈ Icc (0:ℝ) 1 ∧
      r*(a*p n)^8 ∈ Icc (0:ℝ) 1 ∧
      (∃ m : ℕ, α*n ≤ m ∧ 1-(1-r*(a*p n)^8)^m ≤ P n) ∧
      P n ≤ d/2*n*(b*p n)^8) :
    Scale (fun n => n*(p n)^8) P (α*r*a^8) (d/2*b^8) := by
  refine ⟨by positivity, h.mono (fun _ x => x.1),?_,?_⟩
  · filter_upwards [h] with n hn
    obtain ⟨_,hg,⟨m,hm,hl⟩,_⟩ := hn
    refine le_trans ?_ ((elementary hg m).1.trans hl)
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (by
      linarith [mul_le_mul_of_nonneg_right hm hg.1]))) _
  filter_upwards [h] with n hn
  exact hn.2.2.2.trans_eq (by ring)

end Scale
end RenewableSelfRevision.Hardware

