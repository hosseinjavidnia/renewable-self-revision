import RenewableSelfRevision.Ensemble.Competition

open Real Set Filter Topology
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {α γ κ χ a : ℝ} {w : ℕ → ℝ}
theorem power_price (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ) :
    balancePrice κ γ χ ^ (γ+2) =
    (1+γ/2)^(γ+2) * (2/γ)^γ * (κ^2*χ^γ) := by
  rw [balancePrice,mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) hk.le,←rpow_mul (by positivity),
    div_mul_cancel₀ _ (by positivity),rpow_add hk γ 2,rpow_two,
    show 2*χ/(γ*κ) = 2/γ * χ / κ by ring,div_rpow (by positivity) hk.le,
    mul_rpow (by positivity) hx.le]
  field_simp

theorem critical_order {k x : ℝ} (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ) (hj : 0 < k)
    (hy : 0 < x) :
    balancePrice κ γ χ < balancePrice k γ x ↔ κ^2*χ^γ < k^2*x^γ := by
  rw [←rpow_lt_rpow_iff (show 0 ≤ balancePrice κ γ χ by unfold balancePrice;positivity)
    (show 0 ≤ balancePrice k γ x by unfold balancePrice;positivity)
    (show 0 < γ+2 by positivity),power_price hk hg hx,power_price hj hg hy]
  exact mul_lt_mul_iff_right₀ (by positivity)

theorem critical_three (hk : 0 < κ) (hx : 0 < χ) :
    balancePrice κ 1 χ = 3*(κ^2*χ/4)^(1/3:ℝ) := by
  have he := power_price hk one_pos hx
  norm_num [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num] at he
  rw [←rpow_left_inj (show 0 ≤ balancePrice κ 1 χ by unfold balancePrice;positivity)
    (show 0 ≤ 3*(κ^2*χ/4)^(1/3:ℝ) by positivity) (show (3:ℝ) ≠ 0 by norm_num),
    mul_rpow (by positivity) (by positivity),←rpow_mul (by positivity)]
  norm_num
  linarith

variable {Z Y : ℕ → ℝ} {R U c d : ℝ}

theorem win (hz : ∀ᶠ n in atTop, 0 < Z n) (hy : ∀ᶠ n in atTop, 0 < Y n)
    (hr : 0 < R) (hw : Tendsto w atTop atTop)
    (hf : Tendsto (fun n => loss Z R n / w n) atTop (𝓝 c))
    (hg : Tendsto (fun n => loss Y R n / w n) atTop (𝓝 d)) (h : c < d) :
    Tendsto (fun n => Z n / Y n) atTop atTop := by
  have ht := ((hg.sub hf).pos_mul_atTop (sub_pos.mpr h) hw)
  refine (tendsto_exp_atTop.comp ht).congr' ?_
  filter_upwards [hz,hy,hw.eventually (eventually_gt_atTop 0)] with n hn hm ht'
  simp only [Function.comp_apply]
  rw [←sub_div,div_mul_cancel₀ _ ht'.ne']
  have he := competition hn hm hr hr
  rw [div_self hr.ne',Real.log_one] at he
  rw [show loss Y R n-loss Z R n = log (Z n/Y n) by linarith,exp_log (by positivity)]

theorem sublinear {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (hd : Tendsto (fun n => loss Z R n / s n) atTop (𝓝 c))
    (h : Tendsto (fun n => s n / w n) atTop (𝓝 0)) :
    Tendsto (fun n => loss Z R n / w n) atTop (𝓝 0) := by
  have he := hd.mul h
  rw [mul_zero] at he
  exact he.congr' (hs.mono fun _ hn => div_mul_div_cancel₀ hn.ne')

theorem exponential (hz : ∀ᶠ n in atTop, 0 < Z n) (hy : ∀ᶠ n in atTop, 0 < Y n)
    (hu : 0 < U) (hr : U < R)
    (hf : Tendsto (fun n => loss Z R n / n) atTop (𝓝 0))
    (hg : Tendsto (fun n => loss Y U n / n) atTop (𝓝 0)) :
    Tendsto (fun n => Z n / Y n) atTop atTop := by
  refine win hz hy (hu.trans hr) tendsto_natCast_atTop_atTop hf ?_
    (log_pos ((one_lt_div hu).mpr hr))
  have he := hg.add_const (log (R/U))
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hy,eventually_gt_atTop (0:ℕ)] with n hn hm
  have hr' := hu.trans hr
  have hm' : 0 < (n:ℝ) := by exact_mod_cast hm
  rw [loss,loss,Real.log_div hn.ne' (pow_pos hu _).ne',
    Real.log_div hn.ne' (pow_pos hr' _).ne',Real.log_div hr'.ne' hu.ne',log_pow,log_pow]
  field_simp
  ring

theorem scales (hg : 0 < γ) (a : ℝ) :
    Tendsto (fun n : ℕ => (log n)^a/(n:ℝ)^(γ/(γ+2))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(γ/(γ+2))/n) atTop (𝓝 0) := by
  refine ⟨(isLittleO_log_rpow_rpow_atTop a (by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)),?_⟩
  have h : γ/(γ+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Pi.inv_apply,Function.comp_apply]
  rw [rpow_sub (Nat.cast_pos.mpr hn),rpow_one,inv_div]

end RenewableSelfRevision.Ensemble
