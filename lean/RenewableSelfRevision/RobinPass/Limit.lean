import RenewableSelfRevision.RobinPass.Weighted

/-! Fixed Brownian horizon first. The capacities in this limit can be any
positive reals tending to infinity. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Markov Markov.Law Coefficient Service Upper MeasureTheory Filter Topology
open scoped Classical
variable {T m : ℝ} (ht : 0 ≤ T) (b : ℝ)

include ht in
theorem lower_limit (hm : 0 ≤ m)
    (hu : m < fullMass X (box Unit) L (price b) T) :
    ∀ᶠ N in atTop, m < mass b N (horizon T N) := by
  rw [← strict_integral ht b] at hu
  apply eventually_iff_seq_eventually.mpr
  intro u h
  have hw : LowerSemicontinuous (strictWeight ht b) :=
    open_weight_lowerSemicontinuous (strict_open T) (by unfold Wiener.terminalWeight; fun_prop)
      (fun _ => Real.exp_nonneg _)
  have he := moving_weighted_lower ((Q.row_invariance () () Y centered ht).comp h)
    (tendsto_const_nhds (x:=(0:ℝ))) (f:=fun p => strictWeight ht b p.2)
    (hw.comp_continuous continuous_snd) (fun _ => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)
    ((Wiener.terminal_integrable L ht (price b)).indicator (strict_open T).measurableSet)
    (fun _ => Q.distribution_integrable ..) hm hu
  filter_upwards [he,h.eventually (eventually_gt_atTop (0:ℝ))] with n hn hpos
  exact hn.trans_le (walk_lower ht b hpos)

include ht in
theorem upper_limit (hu : fullMass X (box Unit) L (price b) T < m) :
    ∀ᶠ N in atTop, mass b N (horizon T N) < m := by
  have hg := box_geometry (κ:=Unit)
  rw [full_eq _ _ _ _ ht hg.compact.isClosed,
    ← zero_margin_integral _ _ _ _ _ hg.compact.isClosed ⟨_,hg.box⟩] at hu
  have he := weighted_upper Q () Y ht (price b) _ centered (relaxed_closed X T (box Unit))
    (tendsto_id.const_div_atTop (2:ℝ)) hu
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with N hN hpos
  exact (walk_upper ht b hpos).trans_lt (hN ())

include ht in
theorem mass_limit : Tendsto (fun N => mass b N (horizon T N)) atTop
    (𝓝 (fullMass X (box Unit) L (price b) T)) := by
  refine tendsto_order.mpr ⟨fun m hm => ?_,fun _ => upper_limit ht b⟩
  rcases le_or_gt 0 m with h | h
  · exact lower_limit ht b h hm
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hn
    refine h.trans_le (le_trans ?_ (walk_lower ht b hn))
    exact integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

theorem exponent_limit (ht' : 0 < T) (c r : ℝ) :
    Tendsto (fun N => c * Real.exp ((horizon T N:ℝ)*(r/N^2))) atTop
      (𝓝 (c * Real.exp (T*r))) := by
  have he := (Real.continuous_exp.tendsto _).comp ((horizon_tendsto ht').mul_const r)
  refine Tendsto.congr' ?_ (he.const_mul c)
  exact Eventually.of_forall fun _ => by simp only [Function.comp_apply]; ring_nf

end RenewableSelfRevision.RobinPass
