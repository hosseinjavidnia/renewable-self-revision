import RenewableSelfRevision.Size.Laplace

noncomputable section
namespace RenewableSelfRevision.Tenure
open Size Set Filter Topology Real
open scoped Classical
variable {p b : ℕ → ℝ} {M : ℕ → ℕ} {a κ ε γ : ℝ} {F : ℕ → ℕ → ℝ}

theorem cutoff (hp : Size.Formation p κ γ) (hf : Service F)
    (hr : Result p F b γ a) (he : 0 < ε)
    (hm : ∀ᶠ n in atTop, 1+ε ≤ M n / b n) (hb : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n => selected p F n (Iic (M n)) / mix p F n) atTop (𝓝 1) := by
  have hh := hr.concentration ε he
  have ht := hh.const_sub 1
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [hr.positive,hm,hb] with n hn h h'
    change 1-outsideMass p F b ε n/mix p F n ≤ _
    rw [sub_le_iff_le_add,←add_div,one_le_div hn]
    rw [outsideMass,selected,selected,mix,
      ←((hp.finite hf n).indicator _).tsum_add ((hp.finite hf n).indicator _)]
    refine (hp.finite hf n).tsum_le_tsum (fun B => ?_)
      (((hp.finite hf n).indicator _).add ((hp.finite hf n).indicator _))
    have hu : 0 ≤ p B * F B n := mul_nonneg (hp.nn _) (hf.nn _ _)
    by_cases hB : B ∈ Iic (M n)
    · rw [indicator_of_mem hB]
      apply le_add_of_nonneg_right
      by_cases ho : B ∈ outside b ε n
      · rw [indicator_of_mem ho]; exact hu
      rw [indicator_of_notMem ho]
    have ho : B ∈ outside b ε n := by
      have hx : M n < B := not_le.mp hB
      have hl := h.trans (div_le_div_of_nonneg_right
        (show (M n:ℝ) ≤ B by exact_mod_cast hx.le) h'.le)
      exact (show ε ≤ (B:ℝ)/b n-1 by linarith).trans (le_abs_self _)
    rw [indicator_of_notMem hB,indicator_of_mem ho,zero_add]
  filter_upwards [hr.positive] with n hn
  rw [div_le_one hn]
  refine ((hp.finite hf n).indicator _).tsum_le_tsum (fun B => ?_) (hp.finite hf n)
  by_cases hB : B ∈ Iic (M n)
  · rw [indicator_of_mem hB]
  rw [indicator_of_notMem hB]
  exact mul_nonneg (hp.nn _) (hf.nn _ _)

end RenewableSelfRevision.Tenure
