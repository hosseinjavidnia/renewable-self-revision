import RenewableSelfRevision.RobinPass.Chain
import RenewableSelfRevision.Multiplier.Curve

/-! Any measurable endpoint test containing a nonempty interior interval
has the same exponential rate. This includes the unrestricted endpoint. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Service Upper MeasureTheory Filter Topology Set
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)
  {T w δ a b x r : ℝ} {H : Set ℝ}

theorem episode_lower (hv : 0 < variance R D) (hx : 0 ≤ x) (hx' : x < w)
    (ha : 0 ≤ a) (hb : b ≤ w) (hab : a < b) (hH : MeasurableSet H) (hi : Ioo a b ⊆ H)
    (hr : r < rate R D g w) :
    ∀ᶠ T in atTop, 0 < episode R D g T w x H ∧ r < Real.log (episode R D g T w x H)/T := by
  obtain ⟨δ,hd,hw,hx'',hab',h⟩ := choose_margin R D g hx hx' hab hr
  obtain ⟨c,hc,hc'⟩ := chain_lower R D g hv hd hw hx'' ha hb hab' hH hi
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have he := (full_rate R D g hv hw).eventually_const_lt hq'
  have he' := (constant_limit (mul_pos hc (Real.exp_pos (-(3:ℝ)*q))) q).eventually_const_lt hq
  have hs : Tendsto (fun t : ℝ => t-3) atTop atTop := by
    refine tendsto_atTop.mpr fun y => ?_
    filter_upwards [eventually_ge_atTop (y+3)] with t h
    linarith
  filter_upwards [he', hs.eventually he,
    eventually_gt_atTop (3:ℝ)] with T ht ht' hT
  have hp : 0 < T-3 := by linarith
  change q < Real.log (fullMass R (interval (w-2*δ)) D g (T-3))/(T-3) at ht'
  have hl := (Real.lt_log_iff_exp_lt (full_positive R D g hw hp.le)).mp
    ((lt_div_iff₀ hp).mp ht')
  have lower : c * Real.exp (-(3:ℝ)*q) * Real.exp (T*q) ≤ episode R D g T w x H := by
    rw [mul_assoc,← Real.exp_add,show -3*q+T*q = q*(T-3) by ring]
    have hb' := hc' (T-3) hp.le
    rw [sub_add_cancel] at hb'
    exact (mul_le_mul_of_nonneg_left hl.le hc.le).trans hb'
  exact ⟨lt_of_lt_of_le (by positivity) lower,ht.trans_le (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) lower) (by linarith : 0 ≤ T))⟩

theorem episode_rate (hv : 0 < variance R D) (hx : 0 ≤ x) (hx' : x < w)
    (ha : 0 ≤ a) (hb : b ≤ w) (hab : a < b) (hH : MeasurableSet H) (hi : Ioo a b ⊆ H) :
    Tendsto (fun T => Real.log (episode R D g T w x H)/T) atTop (𝓝 (rate R D g w)) := by
  have hw := hx.trans_lt hx'
  refine tendsto_order.mpr ⟨fun _ h =>
    (episode_lower R D g hv hx hx' ha hb hab hH hi h).mono (fun _ ht => ht.2),?_⟩
  intro r hr
  have he := episode_lower R D g hv hx hx' ha hb hab hH hi
    (sub_lt_self (rate R D g w) one_pos)
  filter_upwards [he,(full_rate R D g hv hw).eventually_lt_const hr,
    eventually_gt_atTop (0:ℝ)] with T hp ht hT
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Real.log_le_log hp.1 (episode_upper R D g hT.le hw hx H)) hT.le) ht

theorem initial_rate (hv : 0 < variance R D) (hx : 0 ≤ x) (hx' : x < w) :
    Tendsto (fun T => Real.log (episode R D g T w x univ)/T) atTop (𝓝 (rate R D g w)) :=
  episode_rate R D g hv hx hx' le_rfl le_rfl (hx.trans_lt hx') MeasurableSet.univ (subset_univ _)

theorem terminal_rate (hv : 0 < variance R D) (hx : 0 ≤ x) (hx' : x < w)
    (ha : 0 ≤ a) (hb : b ≤ w) (hab : a < b) :
    Tendsto (fun T => Real.log (episode R D g T w x (Ioo a b))/T) atTop (𝓝 (rate R D g w)) :=
  episode_rate R D g hv hx hx' ha hb hab measurableSet_Ioo (Subset.refl _)

theorem single_chi (hv : 0 < variance R D) :
    chi R D = Real.pi^2 * variance R D / 8 := by
  rw [chi_eq,unit_pressure R D 0 hv]
  have hz : drift D 0 = 0 := map_zero D
  rw [hz,map_zero,Pi.zero_apply,zero_div,Multiplier.eigen_zero]
  simp [energy_real]
  ring

end RenewableSelfRevision.RobinPass
