import RenewableSelfRevision.Robin.Continuous
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Scalar Robin optimization

The parameter q is the fraction of variance explained by the marks.
The inverse function calculation gives the slope at zero directly.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Robin Filter Real Set Topology

variable {b q r : ℝ}

theorem mid_mem : π/2 ∈ Ioo (0:ℝ) π :=
  ⟨pi_div_two_pos,by linarith [pi_pos]⟩

theorem beta_mid : beta (π/2) = 0 := by simp [beta]

theorem eigen_zero : eigen 0 = π^2/4 := by
  rw [← beta_mid,trig_eigen mid_mem]
  ring

theorem eigen_deriv : HasDerivAt eigen 2 0 := by
  let f := fun b => √(eigen b)
  have he : f 0 = π/2 := by rw [show f 0 = √(eigen 0) from rfl,← beta_mid,
    trig_eigen mid_mem,sqrt_sq pi_div_two_pos.le]
  have hc : ContinuousAt f 0 := continuous_eigen.continuousAt.sqrt
  have hd : HasDerivAt beta (π/2) (f 0) := by
    rw [he]
    simpa using beta_deriv mid_mem
  have hn : ∀ᶠ b in 𝓝 (0:ℝ), beta (f b) = b ∧ f b ^ 2 = eigen b := by
    filter_upwards [eventually_gt_nhds (show (-1:ℝ)<0 by norm_num)] with b hb
    obtain ⟨k,hk,rfl⟩ := exists_trig hb
    simp only [f,trig_eigen hk,sqrt_sq hk.1.le,and_self]
  have h := (HasDerivAt.of_local_left_inverse hc hd pi_div_two_pos.ne' (hn.mono
    fun _ e => e.1)).pow 2
  rw [he,show (↑(2:ℕ):ℝ) * (π/2) ^ (2-1:ℕ) * (π/2)⁻¹ = 2 by
    norm_num; field_simp [pi_ne_zero]] at h
  exact h.congr_of_eventuallyEq (hn.mono fun _ e => e.2.symm)

theorem eigen_limit : Tendsto eigen atTop (𝓝 (π^2)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨b,rfl⟩ := realize hl
    exact (eventually_gt_atTop b).mono fun _ hb => strictMono_eigen hb
  · intro u hu
    exact .of_forall fun b => (ground b).below.trans hu

def value (q b : ℝ) := eigen b - (1/q-1)*b^2

def K (q : ℝ) := if q = 0 then π^2/4 else sSup (value q '' Ici 0)

theorem value_zero (q : ℝ) : value q 0 = π^2/4 := by simp [value,eigen_zero]

theorem value_deriv (q : ℝ) : HasDerivAt (value q) 2 0 := by
  unfold value
  simpa only [Pi.pow_apply, zero_pow (by decide : 2 - 1 ≠ (0:ℕ)), mul_zero, zero_mul, sub_zero] using eigen_deriv.sub (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (1/q-1))

theorem improve (q : ℝ) : ∃ b, 0 < b ∧ π^2/4 < value q b := by
  have h := (value_deriv q).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually_const_lt (show (0:ℝ)<2 by norm_num))).exists
  change 0 < b at hb
  simp only [zero_add,value_zero,smul_eq_mul,inv_mul_eq_div] at hb'
  exact ⟨b,hb,sub_pos.mp ((div_pos_iff_of_pos_right hb).mp hb')⟩

theorem penalty_nonneg (hq : 0 < q) (hq' : q ≤ 1) : 0 ≤ 1/q-1 :=
  sub_nonneg.mpr ((le_div_iff₀ hq).mpr (by simpa using hq'))

theorem value_lt_pi (hq : 0 < q) (hq' : q ≤ 1) (b : ℝ) : value q b < π^2 :=
  (sub_le_self _ (mul_nonneg (penalty_nonneg hq hq') (sq_nonneg _))).trans_lt (ground b).below

theorem value_le (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 ≤ b) : value q b ≤ K q := by
  rw [K,if_neg hq.ne']
  refine le_csSup ⟨π^2,?_⟩ ⟨b,hb,rfl⟩
  rintro _ ⟨t,_,rfl⟩
  exact (value_lt_pi hq hq' _).le

theorem K_le (hq : 0 < q) (h : ∀ b, 0 ≤ b → value q b ≤ r) : K q ≤ r := by
  rw [K,if_neg hq.ne']
  exact csSup_le ⟨_,0,left_mem_Ici,rfl⟩ (by rintro _ ⟨b,hb,rfl⟩; exact h b hb)

theorem K_zero : K 0 = π^2/4 := by simp [K]

theorem K_one : K 1 = π^2 := by
  apply le_antisymm (K_le one_pos (fun _ _ => (value_lt_pi one_pos le_rfl _).le))
  apply le_of_tendsto eigen_limit
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  simpa [value] using value_le one_pos le_rfl hb

theorem K_gt_zero (hq : 0 < q) (hq' : q ≤ 1) : π^2/4 < K q := by
  obtain ⟨b,hb,hv⟩ := improve q
  exact hv.trans_le (value_le hq hq' hb.le)

theorem all_le_K (hq : 0 < q) (hq' : q ≤ 1) (b : ℝ) : value q b ≤ K q := by
  rcases le_total 0 b with hb|hb
  · exact value_le hq hq' hb
  have he := strictMono_eigen.monotone hb
  rw [eigen_zero] at he
  exact ((sub_le_self _ (mul_nonneg (penalty_nonneg hq hq') (sq_nonneg b))).trans he).trans
    (K_gt_zero hq hq').le

end RenewableSelfRevision.Multiplier

