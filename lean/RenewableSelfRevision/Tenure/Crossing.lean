import RenewableSelfRevision.Tenure.Age

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Topology

variable {a c z : ℝ} {n : ℝ → ℕ} {Z P : ℝ → ℕ → ℝ} {X : ℕ → ℝ}

theorem surplus_window (ha : 0 < a) : Window log a 1 := by
  refine ⟨tendsto_log_atTop,?_,?_⟩
  · simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  intro f hf
  have hh := ((hf.log (by positivity)).div_atTop tendsto_log_atTop).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hf.eventually (lt_mem_nhds (one_div_pos.mpr ha)),
    eventually_gt_atTop (1:ℝ)] with t h₁ h₂
  have ht : 0 < t := by linarith
  have h₃ : 0 < f t := (div_pos_iff_of_pos_right ht).mp h₁
  rw [log_div h₃.ne' ht.ne',sub_div,div_self (log_pos h₂).ne',sub_add_cancel]

theorem balance_window (ha : 0 < a) :
    Window (fun t => t^(1/3:ℝ)) a ((1/a)^(1/3:ℝ)) := by
  refine ⟨tendsto_rpow_atTop (by norm_num),?_,?_⟩
  · refine (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [show -(2/3:ℝ) = 1/3-1 by norm_num,Real.rpow_sub_one ht.ne']
  intro f hf
  apply (hf.rpow_const (by left;positivity)).congr'
  filter_upwards [hf.eventually (lt_mem_nhds (one_div_pos.mpr ha)),
    eventually_gt_atTop (0:ℝ)] with t h₁ h₂
  exact div_rpow ((div_pos_iff_of_pos_right h₂).mp h₁).le h₂.le _

theorem critical_expansion (h : Matches Z P X a) (ha : 0 < a) (j : ℕ)
    (hx : Tendsto (fun i : ℕ => -log (X i)/(i:ℝ)^(1/3:ℝ)) atTop (𝓝 c))
    (T : ℕ → ℝ) (ht : ∀ᶠ i in atTop, 0 ≤ T i) :
    Tendsto (fun i : ℕ =>
      (log (Z (T i) i / P (T i) i) - (i*a - T i + j*log i - c*(i:ℝ)^(1/3:ℝ))) /
      (i:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  have hh := ((h.expansion (balance_window ha).grows hx tendsto_id ht).sub
    (((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (j:ℝ))).add_const c
  rw [mul_zero,sub_zero,neg_add_cancel] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  simp only [Function.comp_apply,id_eq]
  have h' : (0:ℝ) < (i:ℝ)^(1/3:ℝ) := by positivity
  field_simp
  ring

theorem surplus_expansion (h : Matches Z P X a) (ha : 0 < a) {κ α : ℝ} {j : ℕ}
    (hx : Tendsto (fun i : ℕ => -log (X i)/log i) atTop (𝓝 (κ/α-j)))
    (T : ℕ → ℝ) (ht : ∀ᶠ i in atTop, 0 ≤ T i) :
    Tendsto (fun i : ℕ =>
      (log (Z (T i) i / P (T i) i) - (i*a - T i + (j-κ/α)*log i)) /
      log i) atTop (𝓝 0) := by
  have hh := (h.expansion (surplus_window ha).grows hx tendsto_id ht).add_const (κ/α-j)
  rw [neg_add_cancel] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with i hi
  simp only [id_eq]
  have h' := log_pos (show (1:ℝ) < i by exact_mod_cast hi)
  field_simp
  ring

theorem critical_crossing (h : Matches Z P X a) (ha : 0 < a)
    (hx : Tendsto (fun i : ℕ => -log (X i)/(i:ℝ)^(1/3:ℝ)) atTop (𝓝 c))
    (hn : Tendsto (fun t => (n t - t/a) / t^(1/3:ℝ)) atTop (𝓝 z)) :
    (z < c/a^(4/3:ℝ) → Tendsto (fun t => Z t (n t) / P t (n t)) atTop (𝓝 0)) ∧
    (c/a^(4/3:ℝ) < z → Tendsto (fun t => Z t (n t) / P t (n t)) atTop atTop) := by
  have he : c/a^(4/3:ℝ) = c*(1/a)^(1/3:ℝ)/a := by
    rw [show (4/3:ℝ) = 1/3 + 1 by norm_num,rpow_add ha,rpow_one,one_div a,
      inv_rpow ha.le]
    ring
  rw [he]
  exact h.divide ha (balance_window ha) hx hn

theorem surplus_crossing (h : Matches Z P X a) (ha : 0 < a)
    (hx : Tendsto (fun i : ℕ => -log (X i)/log i) atTop (𝓝 c))
    (hn : Tendsto (fun t => (n t - t/a) / log t) atTop (𝓝 z)) :
    (z < c/a → Tendsto (fun t => Z t (n t) / P t (n t)) atTop (𝓝 0)) ∧
    (c/a < z → Tendsto (fun t => Z t (n t) / P t (n t)) atTop atTop) := by
  simpa only [mul_one] using h.divide ha (surplus_window ha) hx hn

end RenewableSelfRevision.Tenure
