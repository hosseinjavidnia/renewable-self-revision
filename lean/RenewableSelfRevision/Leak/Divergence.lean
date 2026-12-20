import RenewableSelfRevision.Leak.Vanishing

/-! The terminal correction is bounded by the width and hence contributes
nothing to the rate. The one-sided optimized cost diverges at the exact
threshold after the long-time limit. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical
variable {ℓ a T z : ℝ} (ht : 0 ≤ T) (hl : 0 < ℓ) (ha : 0 < a) (hz : 0 ≤ z)
include ht hl

theorem scalar_mass (a z : ℝ) :
    mass L X (drain ℓ) (box a) (price z) T =
      ∫ w in event (drain ℓ) (box a) T 0,
        terminalWeight ht (z • coordinate) (restrictPath T w) ∂law D := by
  have hm := (live_closed (drain_lip hl.le) (G:=box a) isClosed_Icc T 0).measurableSet
  have hi := terminal_measurable ht (z • coordinate)
  rw [mass_eq L X ht,event,←setIntegral_map hm hi.aestronglyMeasurable
    (restrictPath_measurable T).aemeasurable]
  change _ = ∫ w in live (drain ℓ) (box a) T 0,
    terminalWeight ht (z • coordinate) w ∂window (X.comp L) T
  rw [← project_window L X T,setIntegral_map hm hi.aestronglyMeasurable
    (project_continuous X T).measurable.aemeasurable]
  rfl

include ha hz

theorem mass_upper :
    mass L X (drain ℓ) (box a) (price z) T ≤
      exp (z*(a-ℓ*(1-a)*T))*average ℓ a z ht := by
  let c := exp (z*(a-ℓ*(1-a)*T))
  have hi := (best_int ht hl.le hz a).const_mul c
  rw [scalar_mass ht hl,average,←integral_const_mul,
    ← integral_indicator (event_measurable (G:=box a) 0 (drain_lip hl.le) isClosed_Icc T)]
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => (exp_pos _).le) _
  filter_upwards [starts_zero D] with w hw
  change _ ≤ c * best ℓ a z ht w
  by_cases hu : w ∈ event (drain ℓ) (box a) T 0
  · have hs : 0 ∈ starts ℓ a T w := ⟨⟨le_rfl,fun _ => ha.le⟩,hu⟩
    rw [indicator_of_mem hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (best_lower ht hl.le hz hs) (exp_pos _).le)
    have he : terminal ℓ ht 0 w () ≤ a := (hu (lastTime ht)).2 ()
    rw [terminalWeight,window_val,←exp_add,exp_le_exp,penalty,change,hw]
    change z * w T.toNNReal () ≤ z * _ + -(z*(terminal ℓ ht 0 w () - 0 -
      (w T.toNNReal ()-0) - ℓ*(1-a)*T))
    linarith [mul_le_mul_of_nonneg_left he hz]
  rw [indicator_of_notMem hu]
  exact mul_nonneg (exp_pos _).le (best_nn _ _ _ _ _)

omit ht in
theorem pressure_upper {r : ℝ} (hr : average ℓ a z zero_le_one ≤ exp r) :
    shifted ℓ a (ℓ*(1-a)) z ≤ r := by
  have hn : 0 ≤ average ℓ a z zero_le_one := integral_nonneg (fun _ => best_nn _ _ _ _ _)
  have he : ∀ᶠ n : ℕ in atTop, shifted ℓ a (ℓ*(1-a)) z ≤ r + z*a/n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    have hp : (0:ℝ) < n := by exact_mod_cast h
    have hu := (pressure_bound L X rank (drain_lip hl.le) (drain_ordered hl.le)
      (domain ha) (price z) hp).trans ((mass_upper hp.le hl ha hz).trans
      (mul_le_mul_of_nonneg_left ((average_iterate hl.le hz a n).trans
        (pow_le_pow_left₀ hn hr n)) (exp_pos _).le))
    rw [← exp_nat_mul,← exp_add,exp_le_exp] at hu
    rw [shifted,P,←sub_le_iff_le_add',le_div_iff₀ hp]
    linarith
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop.const_div_atTop (z*a)).const_add r) he
  simpa using h

omit ht hz in
theorem threshold_limit :
    Tendsto (shifted ℓ a (ℓ*(1-a))) atTop atBot := by
  refine tendsto_atBot.mpr fun r => ?_
  filter_upwards [eventually_ge_atTop (0:ℝ),(average_limit hl a).eventually_le_const
    (exp_pos r)] with z hz hu
  exact pressure_upper hl ha hz hu

omit ht hz in
theorem divergence :
    Tendsto (fun δ => -optimum ℓ a δ) (𝓝[>] (ℓ*(1-a))) atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨z,hz,hz'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((threshold_limit hl ha).eventually (eventually_lt_atBot (-r)))).exists
  have hc : Continuous (fun δ => shifted ℓ a δ z) := by unfold shifted; fun_prop
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      ((hc.tendsto _).eventually_lt_const hz')] with δ hd hu
  exact le_neg.mpr (((minimum hl ha (show ℓ*(1-a) < δ from hd)).2 z hz).trans hu.le)

end RenewableSelfRevision.Leak
