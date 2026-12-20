import RenewableSelfRevision.HistoricalFieldForward.Identity
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Estimate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A : Ω → ℕ → ℝ}
def mgf (N A : Ω → ℕ → ℝ) (θ : ℝ) (n : ℕ) (z : Ω) :=
  ENNReal.ofReal (exp (θ * N z n - (exp θ-1) * A z n))
variable (hm : ∀ θ n, Measurable (mgf N A θ n))
    (he : ∀ θ n, (∫⁻ z, mgf N A θ n z ∂μ) = 1)

include hm he in
theorem tail (θ : ℝ) (hθ : θ ≠ 0) : ∀ᵐ z ∂μ, ∀ᶠ n in atTop,
    θ * (N z n / (n:ℝ)) ≤ (exp θ - 1) * (A z n / (n:ℝ)) + θ^2 := by
  let q := ENNReal.ofReal (exp (-(θ^2)))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hθ]))
  let f (z : Ω) := ∑' n, q^n * mgf N A θ n z
  have hf n : Measurable (fun z => q^n * mgf N A θ n z) := measurable_const.mul (hm θ n)
  have hi : ∫⁻ z, f z ∂μ ≠ ⊤ := by
    unfold f
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    simp_rw [lintegral_const_mul _ (hm θ _),he,mul_one]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne'
  filter_upwards [ae_lt_top' (Measurable.ennreal_tsum hf).aemeasurable hi] with z hz
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
  filter_upwards [ht.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with n hn hn'
  change ENNReal.ofReal (exp (-(θ^2))) ^ n * ENNReal.ofReal (exp _) < 1 at hn
  rw [← ENNReal.ofReal_pow (exp_pos _).le,← Real.exp_nat_mul,
    ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,ENNReal.ofReal_lt_one,exp_lt_one_iff] at hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  rw [← mul_div_assoc,← mul_div_assoc,add_comm _ (θ^2),← sub_le_iff_le_add,← sub_div,div_le_iff₀ hpos]
  linarith

end Estimate

end RenewableSelfRevision.HistoricalFieldForward
