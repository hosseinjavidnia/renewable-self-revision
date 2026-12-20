import RenewableSelfRevision.ReturnTime.Cycle
import RenewableSelfRevision.HistoricalDynamics.Critical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal Classical
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U V G : Ω → ℝ} {D : I → Ω → ℝ} [Fintype I]

/-- Supply and gross expenditures are accumulated in the same interval.
The absolute stock mean need not be finite. -/
theorem balanced (same : IdentDistrib U V μ μ)
    (hu : 0 ≤ᵐ[μ] U) (hv : 0 ≤ᵐ[μ] V)
    (hg : Integrable G μ) (hd : ∀ i, Integrable (D i) μ)
    (he : ∀ᵐ w ∂μ, V w-U w = G w-∑ i, D i w) :
    (∫ w, G w ∂μ) = ∑ i, ∫ w, D i w ∂μ := by
  change (fun w => V w-U w) =ᵐ[μ] (fun w => G w-∑ i, D i w) at he
  have hh := integrable_finset_sum Finset.univ (fun i _ => hd i)
  have he' := HistoricalDynamics.Shared.truncate U V same hu hv ((hg.sub hh).congr he.symm)
  rw [integral_congr_ae he,integral_sub hg hh,integral_finset_sum _ (fun i _ => hd i)] at he'
  exact sub_eq_zero.mp he'

theorem positive_supply (same : IdentDistrib U V μ μ)
    (hu : 0 ≤ᵐ[μ] U) (hv : 0 ≤ᵐ[μ] V)
    (hg : Integrable G μ) (hd : ∀ i, Integrable (D i) μ)
    (he : ∀ᵐ w ∂μ, V w-U w = G w-∑ i, D i w)
    (hn : ∀ i, 0 ≤ᵐ[μ] D i) (j : I) (hj : 0 < μ (Function.support (D j))) :
    0 < ∫ w, G w ∂μ := by
  rw [balanced same hu hv hg hd he]
  exact lt_of_lt_of_le ((integral_pos_iff_support_of_nonneg_ae (hn j) (hd j)).mpr hj)
    (Finset.single_le_sum (f:=fun i => ∫ w, D i w ∂μ)
      (fun i _ => integral_nonneg_of_ae (hn i)) (Finset.mem_univ j))

theorem discounted {d : ℝ} (hd : 0 < d) (r : ℝ) :
    (∫ t in Ioi (0:ℝ), r*exp (-(d*t))) = r/d := by
  simp_rw [←neg_mul]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hd)]
  simp [div_eq_mul_inv]

theorem loss {d : ℝ} (hd : 0 < d) (A : ℕ → Set Ω)
    (h : ∀ n, μ.real (A n) ≤ exp (-(d*n))) :
    μ (⋂ n, A n) = 0 := by
  have he : Tendsto (fun n : ℕ => -(d*n:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  have hv : μ.real (⋂ n, A n) ≤ 0 := by
    apply ge_of_tendsto' (tendsto_exp_atBot.comp he)
    intro n
    exact (measureReal_mono (iInter_subset A n)).trans (h n)
  exact (ENNReal.toReal_eq_zero_iff _ |>.mp (le_antisymm hv measureReal_nonneg)).resolve_right
    (measure_ne_top μ _)
end RenewableSelfRevision.ReturnTime
