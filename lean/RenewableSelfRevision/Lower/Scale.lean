import RenewableSelfRevision.Lower.Rate

/-! Scale separation, including a nonuniform shrinking inner radius.
Fix dilation first, then horizon. The actual capacity threshold may depend
on both. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Filter Topology Real

variable {a T d γ r c : ℝ} {e : ℝ → ℝ}

theorem scale_atTop (ha : 0 < a) : Tendsto (fun B : ℝ => B/a) atTop atTop :=
  tendsto_id.atTop_div_const ha

theorem shrink_margin (ha : 0 < a) (hg : 0 < γ) (hd : 0 ≤ d)
    (hs : d < (a-1)*γ) (K : ℝ) (hk : 0 ≤ K) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ B in atTop, B/a ≤ (1-e B)*B ∧ B/a*d+5*K ≤ ((1-e B)*B - B/a)*γ := by
  have h1 := (scale_atTop ha).const_div_atTop (5*K)
  have h2 := (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul_const a).sub_const 1
  have h := ((h2.mul_const γ).sub (h1.const_add d)).eventually_const_lt
    (show (0:ℝ) < _ by simpa using sub_pos.mpr hs)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with B hB hp
  have hb : 0 < B/a := div_pos hp ha
  have hmul := mul_le_mul_of_nonneg_left (sub_pos.mp hB).le hb.le
  change B/a*(d+5*K/(B/a)) ≤ B/a*(((1-e B)*a-1)*γ) at hmul
  rw [mul_add,mul_div_cancel₀ _ hb.ne',← mul_assoc,mul_sub,mul_one,← mul_assoc (B/a) _ a,
    mul_right_comm (B/a),div_mul_cancel₀ _ ha.ne',mul_comm B] at hmul
  exact ⟨le_of_sub_nonneg (nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ B/a*d+5*K).trans hmul) hg),hmul⟩

theorem scale_margin (ha : 0 < a) (ht : 0 < T)
    (hr : T*(r/a^2) < log (c/2)) :
    ∀ᶠ B in atTop, (horizon T (B/a):ℝ)*(r/B^2) < log (c/2) := by
  filter_upwards [(((Upper.horizon_tendsto ht).comp (scale_atTop ha)).mul_const
    (r/a^2)).eventually_lt_const hr,eventually_gt_atTop (0:ℝ)] with B hB hp
  apply lt_of_eq_of_lt _ hB
  change (horizon T (B/a):ℝ)*(r/B^2) = (horizon T (B/a):ℝ)/(B/a)^2*(r/a^2)
  field_simp

end RenewableSelfRevision.Lower
