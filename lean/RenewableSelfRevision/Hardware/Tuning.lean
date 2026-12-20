import RenewableSelfRevision.Hardware.Strain
import RenewableSelfRevision.Hardware.Arrhenius

open Set Real Filter Topology RenewableSelfRevision.Learning RenewableSelfRevision.Predictor
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- Two activated rates implement the chosen catalytic response. -/
theorem barriers {k K β ν : ℝ} (hk : 0 < k) (hK : k < K) (hn : K < ν) (hb : 0 < β) :
    ∃ B J, 0 < J ∧ J < B ∧ activated ν β B = k ∧ activated ν β B * exp (β*J) = K := by
  let B := log (ν/k)/β
  let J := log (K/k)/β
  have hp := hk.trans hK
  have hq := hp.trans hn
  have h : activated ν β B = k := by
    rw [activated,show β*B = log (ν/k) from mul_div_cancel₀ _ hb.ne',exp_neg, exp_log
      (div_pos hq hk)]
    field_simp
  refine ⟨B,J,div_pos (log_pos ((one_lt_div hk).mpr hK)) hb,
    (div_lt_div_iff_of_pos_right hb).mpr (log_lt_log (div_pos hp hk)
      ((div_lt_div_iff_of_pos_right hk).mpr hn)),h,?_⟩
  rw [h,show β*J = log (K/k) from mul_div_cancel₀ _ hb.ne', exp_log (div_pos hp hk),
    mul_div_cancel₀ _ hk.ne']

theorem hit_rate {b t p : ℝ} (hb : 0 < b) (ht : 0 < t) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ k : ℝ, 0 < k ∧ repair k b t = p := by
  obtain ⟨K,hK,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((repair_large hb.le ht).eventually (lt_mem_nhds hp.2))).exists
  have h : ContinuousOn (fun k => repair k b t) (Icc 0 K) :=
    fun k hk => (show ContinuousAt (fun k => repair k b t) k from
      repair_tendsto tendsto_id tendsto_const_nhds tendsto_const_nhds
        (add_pos_of_nonneg_of_pos hk.1 hb)).continuousWithinAt
  obtain ⟨k,hk,hk'⟩ := intermediate_value_Icc hK.le h
    (show p ∈ Icc (repair 0 b t) (repair K b t) from ⟨by rw [repair_zero]; exact hp.1.le, hh.le⟩)
  refine ⟨k,lt_of_le_of_ne hk.1 ?_,hk'⟩
  intro he
  subst k
  exact hp.1.ne (by simpa [repair_zero] using hk')

def held (k b ℓ t w : ℝ) := strain k b ℓ t * exp (-(ℓ*w))

theorem stored {k b t : ℝ} (hk : 0 < k) (hb : 0 < b) (w : ℝ) :
    Tendsto (fun ℓ => held k b ℓ t w) (𝓝 0) (𝓝 (repair k b t)) := by
  have h (u : ℝ) : Tendsto (fun ℓ => exp (-(ℓ*u))) (𝓝 0) (𝓝 1) :=
    (show Continuous (fun ℓ => exp (-(ℓ*u))) by fun_prop).tendsto' 0 1 (by simp)
  have he : Tendsto (fun ℓ => b-ℓ) (𝓝 0) (𝓝 b) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_sub b
  simpa only [one_mul,mul_one,held,strain_eq] using ((h t).mul
    (repair_tendsto tendsto_const_nhds he tendsto_const_nhds (show 0 < k+b by positivity)
      (t := t))).mul (h w)

theorem low_high {b t m w ε : ℝ} (hb : 0 < b) (ht : 0 < t) (hm : 0 < m)
    (he : 0 < ε) (hw : 0 ≤ w) :
    ∃ k K ℓ ζ : ℝ, 0 < k ∧ k < K ∧ ℓ ∈ Ioo 0 b ∧ 0 < ζ ∧
      repair k b t = 0.0004 ∧ held k b ℓ t w ∈ Ioo 0.00035 0.00045 ∧
      strain k b ℓ t ∈ Ioo 0.00035 0.00045 ∧
      0.999 < repair K b t ∧ 1-ε < held K b ℓ t w ∧ 1-ε < repair ζ ℓ m := by
  obtain ⟨k,hk,hv⟩ := hit_rate hb ht (show (0.0004:ℝ) ∈ Ioo 0 1 by norm_num)
  obtain ⟨K,hK,hg⟩ := ((eventually_gt_atTop k).and
    ((repair_large hb.le ht).eventually (lt_mem_nhds
      (show max (0.999:ℝ) (1-ε) < 1 by exact max_lt (by norm_num) (by linarith))))).exists
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hg
  have hm' := (stored (t := t) hk hb w).eventually
    (Ioo_mem_nhds (show (0.00035:ℝ) < repair k b t by linarith)
      (show repair k b t < (0.00045:ℝ) by linarith))
  have hs := (stored (hk.trans hK) hb w).eventually (lt_mem_nhds hk₂)
  obtain ⟨ℓ,hl,hlo,hhi⟩ := ((show ∀ᶠ ℓ in 𝓝[>] (0:ℝ), ℓ ∈ Ioo 0 b from
    Ioo_mem_nhdsGT hb).and ((hm'.and hs).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ζ,hz,hu⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((repair_large hl.1.le hm).eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))).exists
  have hf := strain_bounds hk (b := b) hl.1.le ht
  have hh : held k b ℓ t w ≤ strain k b ℓ t :=
    mul_le_of_le_one_right ((mul_pos (exp_pos _) (repair_range hk hb.le ht).1).le.trans hf.1)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.1.le hw)))
  exact ⟨k,K,ℓ,ζ,hk,hK,hl,hz,hv,hlo,⟨hlo.1.trans_le hh,hf.2.trans_lt (by linarith)⟩,hk₁,hhi,hu⟩

end RenewableSelfRevision.Hardware
