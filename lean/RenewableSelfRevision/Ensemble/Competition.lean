import RenewableSelfRevision.Ensemble.Prices

open Real Set Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Size
noncomputable section
namespace RenewableSelfRevision.Ensemble

def balancePrice (κ γ χ : ℝ) :=
  (1+γ/2)*κ*(2*χ/(γ*κ))^(γ/(γ+2))

variable {α γ κ χ a : ℝ} {w : ℕ → ℝ}

theorem log_ratio_succ : Tendsto (fun n : ℕ => log (1+(n:ℝ)) / log n) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (ht.const_div_atTop (log 2)).const_add 1
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    exact (one_le_div (log_pos hn')).mpr (log_le_log (by linarith) (by linarith))
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have h := log_le_log (x:=1+(n:ℝ)) (by positivity) (show 1+(n:ℝ) ≤ 2*n by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  simp only [Function.comp_apply]
  rw [div_le_iff₀ (log_pos hn'),add_mul,div_mul_cancel₀ _ (log_pos hn').ne']
  linarith

theorem log_excess (hg : 1 < γ) :
    Tendsto (fun n : ℕ => log (1+(n:ℝ))/(log n)^γ) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := log_ratio_succ.mul ((tendsto_rpow_atTop (sub_pos.mpr hg)).comp ht).inv_tendsto_atTop
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.inv_apply,Function.comp_apply] at hn ⊢
  rw [rpow_sub hn,rpow_one]
  field_simp

theorem log_short (hg : γ < 1) :
    Tendsto (fun n : ℕ => (log n)^γ/log n) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((tendsto_rpow_atTop (sub_pos.mpr hg)).comp ht).inv_tendsto_atTop
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.inv_apply,Function.comp_apply] at hn ⊢
  rw [rpow_sub hn,rpow_one,inv_div]

theorem log_small (hg : 0 < γ) :
    Tendsto (fun n : ℕ => log (1+(n:ℝ))/(n:ℝ)^γ) atTop (𝓝 0) := by
  have he := log_ratio_succ.mul ((isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact div_mul_div_cancel₀ (log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)).ne'

namespace Machine
variable {S : Type*} [Fintype S] {b u q l D : ℝ} (T : Machine S b u q l D)
    {p : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

theorem raw {c d : ℝ} {s : ℕ → ℝ}
    (h : Size.Result p (T.normal P) w γ a) (ha : 0 < a) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hc : Tendsto (fun n => a*w n^γ / s n) atTop (𝓝 c))
    (hd : Tendsto (fun n : ℕ => log (1+(n:ℝ)) / s n) atTop (𝓝 d)) :
    Tendsto (fun n => loss (mix p P) (ideal b u T.root) n / s n) atTop (𝓝 (c-T.degree*d)) := by
  have he := ((T.correction h).mul hc).sub (hd.const_mul (T.degree:ℝ))
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [hw] with n hn
  rw [div_mul_div_cancel₀ (by positivity)]
  ring

theorem critical_price (h : Size.Result p (T.normal P) (criticalSize κ γ χ) γ ((1+γ/2)*κ))
    (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ) :
    Tendsto (fun n => loss (mix p P) (ideal b u T.root) n / (n:ℝ)^(γ/(γ+2)))
      atTop (𝓝 (balancePrice κ γ χ)) := by
  have he := T.raw (c:=balancePrice κ γ χ) h (by positivity)
    ((critical_grows hk hg hx).eventually (eventually_gt_atTop 0)) ?_ (log_small (γ:=γ/(γ+2)) (by positivity))
  · simpa using he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [criticalSize,←rpow_mul (by positivity),show (γ+2)⁻¹*γ = γ/(γ+2) by ring,
    show 2*χ*n/(γ*κ) = 2*χ/(γ*κ)*n by ring,mul_rpow (by positivity) hn'.le,balancePrice]
  field_simp

theorem surplus_price (h : Size.Result p (T.normal P) (surplusSize α) γ κ)
    (hk : 0 < κ) (ha : 0 < α) :
    (1 < γ → Tendsto (fun n => loss (mix p P) (ideal b u T.root) n / (log n)^γ)
      atTop (𝓝 (κ/α^γ))) ∧
    (γ = 1 → Tendsto (fun n => loss (mix p P) (ideal b u T.root) n / log n)
      atTop (𝓝 (κ/α-T.degree))) ∧
    (γ < 1 → Tendsto (fun n => loss (mix p P) (ideal b u T.root) n / log n)
      atTop (𝓝 (-(T.degree:ℝ)))) := by
  have hw := (surplus_grows ha).eventually (eventually_gt_atTop 0)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨fun hg => ?_,fun hg => ?_,fun hg => ?_⟩
  · have he := T.raw (c:=κ/α^γ) h hk hw ?_ (log_excess hg)
    · simpa using he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply] at hn
    rw [surplusSize,div_rpow hn.le ha.le]
    field_simp
  · subst γ
    have he := T.raw (c:=κ/α) h hk hw ?_ log_ratio_succ
    · simpa using he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply] at hn
    rw [surplusSize,rpow_one]
    field_simp
  have he := T.raw (c:=0) h hk hw ?_ log_ratio_succ
  · simpa using he
  have he := (log_short hg).const_mul (κ/α^γ)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply] at hn
  rw [surplusSize,div_rpow hn.le ha.le]
  ring

end Machine
end RenewableSelfRevision.Ensemble
