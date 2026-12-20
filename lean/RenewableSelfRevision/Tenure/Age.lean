import RenewableSelfRevision.Tenure.Comparison

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Topology

variable {a c z m : ℝ} {w : ℝ → ℝ} {n : ℝ → ℕ}
    {Z P : ℝ → ℕ → ℝ} {X : ℕ → ℝ}

structure Window (w : ℝ → ℝ) (a m : ℝ) : Prop where
  grows : Tendsto w atTop atTop
  small : Tendsto (fun t => w t / t) atTop (𝓝 0)
  ratio : ∀ f : ℝ → ℝ, Tendsto (fun t => f t / t) atTop (𝓝 (1/a)) →
    Tendsto (fun t => w (f t) / w t) atTop (𝓝 m)

theorem age_slope (hw : Window w a m)
    (hn : Tendsto (fun t => (n t - t/a) / w t) atTop (𝓝 z)) :
    Tendsto (fun t => n t / t) atTop (𝓝 (1/a)) := by
  have he := (hn.mul hw.small).add_const (1/a)
  rw [mul_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [hw.grows.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℝ)] with t h₁ h₂
  rw [div_mul_div_cancel₀ h₁.ne',sub_div,div_right_comm t a t,div_self h₂.ne',
    sub_add_cancel]

theorem age_rounding (hw : Window w a m) {C : ℝ}
    (hn : ∀ᶠ t in atTop, |(n t : ℝ) - (t/a + z*w t)| ≤ C) :
    Tendsto (fun t => (n t - t/a) / w t) atTop (𝓝 z) := by
  have hl := ((tendsto_const_nhds (x:=-C)).div_atTop hw.grows).add_const z
  have hu := ((tendsto_const_nhds (x:=C)).div_atTop hw.grows).add_const z
  rw [zero_add] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hn,hw.grows.eventually (eventually_gt_atTop 0)] with t ht ht'
    field_simp
    linarith [(abs_le.mp ht).1]
  · filter_upwards [hn,hw.grows.eventually (eventually_gt_atTop 0)] with t ht ht'
    field_simp
    linarith [(abs_le.mp ht).2]

theorem age_grows (ha : 0 < a) (hw : Window w a m)
    (hn : Tendsto (fun t => (n t - t/a) / w t) atTop (𝓝 z)) :
    Tendsto n atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply ((age_slope hw hn).pos_mul_atTop (one_div_pos.mpr ha) tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_mul_cancel₀ _ ht.ne'

theorem Matches.age (h : Matches Z P X a) (ha : 0 < a) (hw : Window w a m)
    (hx : Tendsto (fun i : ℕ => -log (X i)/w i) atTop (𝓝 c))
    (hn : Tendsto (fun t => (n t - t/a) / w t) atTop (𝓝 z)) :
    Tendsto (fun t => log (Z t (n t) / P t (n t)) / w t) atTop (𝓝 (a*z-c*m)) := by
  have hg := age_grows ha hw hn
  have hr := hw.ratio _ (age_slope hw hn)
  have he := (hn.const_mul a).add
    ((h.expansion hw.grows hx hg (eventually_ge_atTop (0:ℝ))).mul hr)
  rw [neg_mul,←sub_eq_add_neg] at he
  refine he.congr' ?_
  filter_upwards [hg.eventually ((hw.grows.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (0:ℝ)))] with t ht
  change 0 < w (n t) at ht
  rw [div_mul_div_cancel₀ ht.ne']
  field_simp
  ring

theorem signs {y : ℝ → ℝ} (hy : ∀ᶠ t in atTop, 0 < y t)
    (hw : Tendsto w atTop atTop)
    (he : Tendsto (fun t => log (y t)/w t) atTop (𝓝 c)) :
    (c < 0 → Tendsto y atTop (𝓝 0)) ∧ (0 < c → Tendsto y atTop atTop) := by
  have he' : (fun t => exp (log (y t)/w t*w t)) =ᶠ[atTop] y := by
    filter_upwards [hy,hw.eventually (eventually_gt_atTop 0)] with t ht h'
    rw [div_mul_cancel₀ _ h'.ne',exp_log ht]
  constructor
  · intro hc
    apply (tendsto_exp_neg_atTop_nhds_zero.comp
      (he.neg.pos_mul_atTop (neg_pos.mpr hc) hw)).congr'
    exact he'.mono fun _ ht => by simpa [Function.comp_def] using ht
  · exact fun hc => (tendsto_exp_atTop.comp (he.pos_mul_atTop hc hw)).congr' he'

theorem Matches.divide (h : Matches Z P X a) (ha : 0 < a) (hw : Window w a m)
    (hx : Tendsto (fun i : ℕ => -log (X i)/w i) atTop (𝓝 c))
    (hn : Tendsto (fun t => (n t - t/a) / w t) atTop (𝓝 z)) :
    (z < c*m/a → Tendsto (fun t => Z t (n t) / P t (n t)) atTop (𝓝 0)) ∧
    (c*m/a < z → Tendsto (fun t => Z t (n t) / P t (n t)) atTop atTop) := by
  have hg := age_grows ha hw hn
  have hp : ∀ᶠ t in atTop, 0 < Z t (n t) / P t (n t) := by
    obtain ⟨L,_,hL,_,hb⟩ := h.bounds
    filter_upwards [hg.eventually h.positive,hg.eventually hb,eventually_ge_atTop (0:ℝ)]
      with t ht ht' ht''
    exact lt_of_lt_of_le (mul_pos hL (mul_pos (exp_pos _) ht)) (ht' _ ht'').1
  obtain ⟨hl,hu⟩ := signs hp hw.grows (h.age ha hw hx hn)
  exact ⟨fun hz => hl (by linarith [(lt_div_iff₀ ha).mp hz]),
    fun hz => hu (by linarith [(div_lt_iff₀ ha).mp hz])⟩

end RenewableSelfRevision.Tenure
