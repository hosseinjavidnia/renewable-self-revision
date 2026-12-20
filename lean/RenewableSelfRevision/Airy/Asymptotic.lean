import RenewableSelfRevision.Airy.Tests

/-! The large-price excess is asymptotic to a₁ k²/2 with k³=2ℓz. The
bounded terms are retained up to the final scalar limit. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

def excess (ℓ a z : ℝ) := -Leak.shifted ℓ a (ℓ*(1-a)) z
def scale (ℓ z : ℝ) := (2*ℓ*z) ^ ((3:ℝ)⁻¹)

variable {ℓ z a c : ℝ} (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c)
include hl

theorem scale_cube (hz : 0 ≤ z) : scale ℓ z ^ 3 = 2*ℓ*z := by
  simpa [scale] using Real.rpow_inv_natCast_pow (x:=2*ℓ*z) (n:=3) (by positivity) (by decide)

theorem scale_limit : Tendsto (scale ℓ) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < (3:ℝ)⁻¹)).comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < 2*ℓ))

include ha ha' hc

theorem below (hc' : c < a₁) :
    ∀ᶠ k : ℝ in atTop, ∀ z, k^3 = 2*ℓ*z → k^2*c/2 - (ℓ+1) ≤ excess ℓ a z := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_gt_atTop (4*ℓ),
    eventually_ge_atTop (c/a)] with k h1 h2 h3 z hk
  have he := (super_test hl ha' hk hc hc' h1 h2 ((div_le_iff₀ ha).mp h3)).pressure hl.le ha
  unfold eigenShift at he
  unfold excess Leak.shifted
  linarith

theorem above (hc' : ai (-c) < 0) :
    ∀ᶠ k : ℝ in atTop, ∀ z, k^3 = 2*ℓ*z → excess ℓ a z ≤ k^2*c/2 + (ℓ^2+1) := by
  let η := -ai (-c)/(2*c)
  have hη : 0 < η := div_pos (neg_pos.mpr hc') (by positivity)
  have hh : ai (-c)+η*c < 0 := by unfold η; field_simp; linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop ((c+1/η)/a)]
    with k h1 h2 z hk
  have he := (sub_test hl ha' hk hc hη hh h1 ((div_lt_iff₀ ha).mp h2)).pressure hl.le ha
  unfold eigenShift at he
  unfold excess Leak.shifted
  linarith

omit hc in
theorem scaled_limit :
    Tendsto (fun z => excess ℓ a z / (scale ℓ z ^2/2)) atTop (𝓝 a₁) := by
  have hh := scale_limit hl
  have he := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hh).atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hb root_pos)
    have h := (he.const_div_atTop (ℓ+1)).eventually_lt_const
      (sub_pos.mpr (max_lt_iff.mp hv).1)
    filter_upwards [eventually_ge_atTop (0:ℝ),h,hh.eventually
      (below hl ha ha' (max_lt_iff.mp hv).2 hv'),he.eventually (eventually_gt_atTop 0)]
      with z hz hu hk hp
    change 0 < scale ℓ z ^2/2 at hp
    change (ℓ+1)/(scale ℓ z ^2/2) < v-b at hu
    rw [lt_div_iff₀ hp]
    linarith [hk z (scale_cube hl hz),(div_lt_iff₀ hp).mp hu]
  · intro b hb
    obtain ⟨v,hv,hv',hn⟩ := negative_left hb
    have h := (he.const_div_atTop (ℓ^2+1)).eventually_lt_const (sub_pos.mpr hv')
    filter_upwards [eventually_ge_atTop (0:ℝ),h,hh.eventually
      (above hl ha ha' (root_pos.trans hv) hn),he.eventually (eventually_gt_atTop 0)]
      with z hz hu hk hp
    change 0 < scale ℓ z ^2/2 at hp
    change (ℓ^2+1)/(scale ℓ z ^2/2) < b-v at hu
    rw [div_lt_iff₀ hp]
    linarith [hk z (scale_cube hl hz),(div_lt_iff₀ hp).mp hu]

omit hc in
theorem large_price :
    Tendsto (fun z => excess ℓ a z / z^((2:ℝ)/3)) atTop
      (𝓝 ((2:ℝ)^(-(1:ℝ)/3) * ℓ^((2:ℝ)/3) * a₁)) := by
  have h := (scaled_limit hl ha ha').const_mul ((2:ℝ)^(-(1:ℝ)/3) * ℓ^((2:ℝ)/3))
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have he : scale ℓ z ^2/2 = (2:ℝ)^(-(1:ℝ)/3) * ℓ^((2:ℝ)/3) * z^((2:ℝ)/3) := by
    rw [scale,← rpow_mul_natCast (by positivity),show (3:ℝ)⁻¹*(↑(2:ℕ):ℝ)=2/3 by norm_num,
      Real.mul_rpow (by positivity) hz.le,Real.mul_rpow (by norm_num) hl.le,
      show (2:ℝ)/3=(-1:ℝ)/3+1 by norm_num,rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    ring
  rw [he]
  field_simp

end RenewableSelfRevision.Airy
