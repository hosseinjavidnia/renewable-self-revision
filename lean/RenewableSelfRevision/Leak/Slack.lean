import RenewableSelfRevision.Leak.Band

/-! The restoring drift confines every path in the small ball. Its
terminal mark contributes a bounded factor at any fixed price. Shifting
that price back gives a common linear lower bound above the threshold. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical
variable {ℓ r a ε z T δ : ℝ}

theorem band_mass (ht : 0 ≤ T) (hl : 0 ≤ ℓ) (hr : 0 ≤ r)
    (ha : r+2*ε ≤ a) (z : ℝ) :
    exp (-(|z| *ε)) * (window L T).real (small ε T) ≤
      mass L X (restore ℓ r) (box a) (price z) T := by
  rw [mass_eq L X ht]
  have hi := terminal_integrable L ht (price z)
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun _ => (exp_pos _).le)
    (Eventually.of_forall (fun _ hw => band ht hl hr ha hw)))
  refine setIntegral_ge_of_const_le (small_closed ε T).measurableSet
    (measure_ne_top _ _) (fun w hw => ?_) hi.integrableOn
  change exp _ ≤ exp (z*w (lastTime ht))
  rw [exp_le_exp]
  have hh := neg_abs_le (z*w (lastTime ht))
  rw [abs_mul] at hh
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (hw _) (abs_nonneg z))) hh

theorem band_pressure (hl : 0 ≤ ℓ) (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ r+2*ε, ∀ z,
      -C ≤ pressure L X (restore ℓ r) (box a) (price z) := by
  obtain ⟨C,hC,he⟩ := small_mass hε
  refine ⟨C,hC,fun a ha z => ?_⟩
  have hd := domain (show 0 < a by linarith)
  have ho : Ordered (restore ℓ r) := ordered_plus (drain_lip hl) (drain_ordered hl) _
  have hp := pressure_limit L X rank (restore_lip hl r) ho hd (price z)
  have ht : Tendsto (fun T : ℝ => -C - (C+|z| *ε)/T) atTop (𝓝 (-C)) := by
    simpa using (tendsto_id.const_div_atTop (C+|z| *ε)).const_sub (-C)
  refine le_of_tendsto_of_tendsto ht hp ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hu := log_le_log (mul_pos (exp_pos _) (exp_pos _))
    ((mul_le_mul_of_nonneg_left (he T hT.le) (exp_pos _).le).trans (band_mass hT.le hl hr ha z))
  rw [←exp_add,log_exp] at hu
  rw [le_div_iff₀ hT,sub_mul,div_mul_cancel₀ _ hT.ne']
  linarith

theorem change_price (hl : 0 ≤ ℓ) (ha : 0 < a) (r z : ℝ) :
    P ℓ a z =
      pressure L X (restore ℓ r) (box a) (price (z+ℓ*(1-r))) -
        z*(ℓ*(1-r)) - (ℓ*(1-r))^2/2 := by
  have ho : Ordered (restore ℓ r) := ordered_plus (drain_lip hl) (drain_ordered hl) _
  have he : plus (restore ℓ r) (X (z+ℓ*(1-r))) = plus (drain ℓ) (X z) := by
    ext x i
    change drain ℓ x i + -(ℓ*(1-r)) + (z+ℓ*(1-r)) = drain ℓ x i + z
    ring
  rw [pressure_def hl ha,pressure_identity L X rank (restore_lip hl r) ho (domain ha),
    standard_price,standard_drift,he]
  ring

theorem slack (hl : 0 < ℓ) (ha : 0 < a) (hd : ℓ*(1-a) < δ) :
    ∃ a₀ δ₀ c R : ℝ, 0 < a₀ ∧ a₀ < a ∧ δ₀ < δ ∧ 0 < c ∧ 0 < R ∧
      ∀ a' ≥ a₀, ∀ δ' ≥ δ₀, ∀ z ≥ 0, c*z-R ≤ shifted ℓ a' δ' z := by
  have he : ∀ᶠ r in 𝓝[<] a, 0 < r ∧ ℓ*(1-r) < δ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (eventually_gt_nhds ha).and
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.eventually_lt
        continuousAt_const hd)
  obtain ⟨r,⟨hr,hr'⟩,hra⟩ := (he.and eventually_mem_nhdsWithin).exists
  obtain ⟨δ₀,hδ,hδ'⟩ := exists_between hr'
  have hε : 0 < (a-r)/4 := by have : r < a := hra; linarith
  obtain ⟨C,hC,hp⟩ := band_pressure hl.le hr.le hε
  refine ⟨r+2*((a-r)/4),δ₀,δ₀-ℓ*(1-r),C+(ℓ*(1-r))^2/2+1,by positivity,
    by linarith, hδ',sub_pos.mpr hδ,by positivity,?_⟩
  intro a' ha' δ' hd' z hz
  have ha'' : 0 < a' := lt_of_lt_of_le (by positivity) ha'
  rw [shifted,change_price hl.le ha'' r]
  linarith [hp a' ha' (z + ℓ*(1-r)), mul_le_mul_of_nonneg_left hd' hz]

end RenewableSelfRevision.Leak
