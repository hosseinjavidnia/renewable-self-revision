import RenewableSelfRevision.Multiplier.Continuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace RenewableSelfRevision.Ensemble.Stationary
open Multiplier Robin Filter Real Set Topology

variable {k x : ℝ}

theorem branch (hk : k ∈ Ioo (π/2) π) :
    0 < beta k ∧ k ∈ Ioo (0:ℝ) π :=
  let ht : k ∈ Ioo (0:ℝ) π := ⟨mid_mem.1.trans hk.1,hk.2⟩
  ⟨beta_mid ▸ beta_mono mid_mem ht hk.1,ht⟩

theorem derivative (hk : k ∈ Ioo (π/2) π) :
    HasDerivAt eigen (2*k^2/(k^2+beta k+beta k^2)) (beta k) := by
  obtain ⟨hb,hk'⟩ := branch hk
  let f := fun b => √(eigen b)
  have he : f (beta k) = k := by simp [f,trig_eigen hk',sqrt_sq hk'.1.le]
  have hc : ContinuousAt f (beta k) := continuous_eigen.continuousAt.sqrt
  have hd : HasDerivAt beta ((k^2+beta k+beta k^2)/k) (f (beta k)) := by
    rw [he]
    convert beta_deriv hk' using 1
    have hs := sin_pos_of_pos_of_lt_pi hk'.1 hk'.2
    have hp := hk'.1
    unfold beta
    field_simp
    linear_combination k * sin_sq_add_cos_sq k
  have hn : ∀ᶠ b in 𝓝 (beta k), beta (f b) = b ∧ f b ^ 2 = eigen b := by
    filter_upwards [eventually_gt_nhds (show -1 < beta k by linarith)] with b he'
    obtain ⟨z,hz,rfl⟩ := exists_trig he'
    simp only [f,trig_eigen hz,sqrt_sq hz.1.le,and_self]
  have hp := hk'.1
  have h := (HasDerivAt.of_local_left_inverse hc hd (by positivity) (hn.mono
    fun _ e => e.1)).pow 2
  rw [he,show (↑(2:ℕ):ℝ)*k^(2-1:ℕ)*((k^2+beta k+beta k^2)/k)⁻¹ =
    2*k^2/(k^2+beta k+beta k^2) by norm_num;field_simp] at h
  exact h.congr_of_eventuallyEq (hn.mono fun _ e => e.2.symm)

def load (k : ℝ) := beta k + (1 + beta k) * (beta k / k)^2

theorem ratio_strict : StrictMonoOn (fun k => beta k / k) (Ioo (π/2) π) := by
  have he {t : ℝ} (ht : t ∈ Ioo (π/2) π) :
      HasDerivAt (fun k => beta k / k) (1/sin t^2) t := by
    have hp := (branch ht).2
    have hs := sin_pos_of_pos_of_lt_pi hp.1 hp.2
    have h := (beta_deriv hp).div (hasDerivAt_id' t) hp.1.ne'
    convert h using 1
    have hh := hp.1
    unfold beta
    field_simp
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (he ht).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro t ht
  have hp := (branch ht).2
  rw [(he ht).deriv]
  exact one_div_pos.mpr (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hp.1 hp.2))

theorem load_strict : StrictMonoOn load (Ioo (π/2) π) := by
  intro t ht z hz htz
  obtain ⟨hp,hh⟩ := branch ht
  have he := beta_mono hh (branch hz).2 htz
  exact add_lt_add_of_lt_of_le he (mul_le_mul (by linarith)
    (pow_le_pow_left₀ (div_pos hp hh.1).le (ratio_strict ht hz htz).le _) (sq_nonneg _)
      (by linarith))

theorem optimum (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ k ∈ Ioo (π/2) π, (1/x-1)*load k = 1 ∧
      K x = k^2-(1/x-1)*beta k^2 ∧
      ∀ z ∈ Ioo (π/2) π, (1/x-1)*load z = 1 → z = k := by
  obtain ⟨b,hb,he⟩ := K_attained hx.1 hx.2
  obtain ⟨k,hk,rfl⟩ := exists_trig (show -1 < b by linarith)
  have hk' : k ∈ Ioo (π/2) π :=
    ⟨(beta_mono.lt_iff_lt mid_mem hk).mp (by rwa [beta_mid]),hk.2⟩
  have hm : IsLocalMax (value x) (beta k) := by
    exact Eventually.of_forall fun z => (all_le_K hx.1 hx.2.le z).trans_eq he
  have hd := hm.hasDerivAt_eq_zero ((derivative hk').sub
    (((hasDerivAt_id' (beta k)).pow 2).const_mul (1/x-1)))
  have hp := hk.1
  have hu : (1/x-1)*load k = 1 := by
    norm_num at hd
    unfold load
    field_simp at hd ⊢
    linarith
  refine ⟨k,hk',hu,?_,fun z hz h => load_strict.injOn hz hk' ?_⟩
  · rw [he,value,trig_eigen hk]
  have ha : 0 < 1/x-1 := sub_pos.mpr ((lt_div_iff₀ hx.1).mpr (by simpa using hx.2))
  exact mul_left_cancel₀ ha.ne' (h.trans hu.symm)

end RenewableSelfRevision.Ensemble.Stationary
