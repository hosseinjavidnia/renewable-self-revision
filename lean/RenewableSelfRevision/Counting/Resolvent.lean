import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Spectral radius strictly below one, including matrices with some
rows of sum exactly one. The real inverse is justified via complexification. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Matrix
open scoped Matrix.Norms.Operator ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)

theorem norm_power (n : ℕ) :
    ‖(M.map Complex.ofReal)^n‖ = ‖M^n‖ := by
  change ‖(Complex.ofRealHom.mapMatrix M)^n‖ = _
  rw [← map_pow,Matrix.linfty_opNorm_def,Matrix.linfty_opNorm_def]
  simp [RingHom.mapMatrix_apply]

theorem summable_matrix
    (hr : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    Summable fun n : ℕ => M^n := by
  obtain ⟨r,h1,h2⟩ := exists_between hr
  let c := r.toReal
  have hf : r ≠ ∞ := ne_top_of_lt (lt_trans h2 ENNReal.one_lt_top)
  have hc : ENNReal.ofReal c = r := ENNReal.ofReal_toReal hf
  have hn : 0 ≤ c := ENNReal.toReal_nonneg
  have hl : c < 1 := by rw [← ENNReal.ofReal_lt_ofReal_iff one_pos,hc,ENNReal.ofReal_one]; exact h2
  have ht := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (M.map Complex.ofReal))
  refine (summable_geometric_of_lt_one hn hl).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually_lt_const h1,eventually_gt_atTop 0] with n hh h
  rw [norm_power,← hc] at hh
  have hb := le_of_not_gt (fun h => hh.not_ge (ENNReal.ofReal_le_ofReal h.le))
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hb n
  rwa [one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) h.ne'] at hu

theorem resolvent
    (hr : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    HasSum (fun n : ℕ => M^n) (1-M)⁻¹ := by
  have hs := summable_matrix M hr
  have he : (∑' n : ℕ, M^n) * (1-M) = 1 := by
    refine tendsto_nhds_unique (hs.hasSum.mul_right (1-M)).tendsto_sum_nat ?_
    have ht := tendsto_const_nhds (x:=(1:Matrix S S ℝ)) |>.sub hs.tendsto_atTop_zero
    rw [sub_zero] at ht
    simpa only [← Finset.sum_mul,geom_sum_mul_neg] using ht
  rw [Matrix.inv_eq_left_inv he]
  exact hs.hasSum

theorem positive_series
    (hr : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    HasSum (fun n : ℕ => M^(n+1)) (M * (1-M)⁻¹) := by
  simpa only [pow_succ'] using (resolvent M hr).mul_left M

end RenewableSelfRevision.Counting
