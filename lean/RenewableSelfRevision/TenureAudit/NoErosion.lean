import RenewableSelfRevision.Tenure.Prevalence

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology Formation Formation.Prevalence Set
open scoped Classical
variable {S : Type*} (g : Greedy S) {q t ξ D : ℝ} (i : S)
variable (hd : g.b ≤ D) (hp : ∀ i, g.P 1 i ≤ D) (he : 0 ≤ ξ) (hz : ξ*D < 1)

include hd hp he in
theorem geometric (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ξ^n*g.run q n true i ∈ Icc (0:ℝ) ((ξ*D)^n) := by
  rw [← earning_eq]
  exact mix_bound hq (fun w h => by simpa [h] using bound_earning g hd hp he i w)

include hd hp he hz in
theorem occupied_sum (hq : q ∈ Icc (0:ℝ) 1) :
    Summable (fun n : ℕ => ξ^n*g.run q n true i) ∧
    occupied g i ξ q ∈ Icc (0:ℝ) ((1-ξ*D)⁻¹) := by
  have hh := geometric g i hd hp he hq
  have hu := summable_geometric_of_lt_one (mul_nonneg he (g.hb.trans hd)) hz
  have hs := hu.of_nonneg_of_le (fun n => (hh n).1) (fun n => (hh n).2)
  exact ⟨hs,tsum_nonneg fun n => (hh n).1,(hs.tsum_le_tsum (fun n => (hh n).2) hu).trans_eq
    (tsum_geometric_of_lt_one (mul_nonneg he (g.hb.trans hd)) hz)⟩

include hd hp he hz in
theorem improves (hq : q ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hqt : q < t) :
    (t-q) * gain g ξ ≤ occupied g i ξ t - occupied g i ξ q := by
  have hu := (occupied_sum g i hd hp he hz ht).1
  have hl := (occupied_sum g i hd hp he hz hq).1
  rw [occupied,occupied,← hu.tsum_sub hl]
  refine le_trans ?_ ((hu.sub hl).le_tsum 2 fun n _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (g.increasing hq ht hqt.le n true i) (pow_nonneg he _)))
  unfold gain
  linarith [mul_le_mul_of_nonneg_left (g.strict hqt i) (sq_nonneg ξ)]

include hd hp he hz in
theorem supply_derivative (hq : q ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (occupied g i ξ) q ∧
    gain g ξ ≤ deriv (occupied g i ξ) q := by
  have hx : ξ*D ∈ Ico (0:ℝ) 1 := ⟨mul_nonneg he (g.hb.trans hd),hz⟩
  have hh : (fun r => duration r (earning g ξ i)) = occupied g i ξ := by
    funext r
    simp [duration,earning_eq,occupied]
  have hs := (differentiable hx hq (bound_earning g hd hp he i)).1.differentiableAt
  rw [hh] at hs
  refine ⟨hs,ge_of_tendsto hs.hasDerivAt.tendsto_slope_zero_right ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hq.2)).filter_mono nhdsWithin_le_nhds] with s hs ht
  have hs' : 0 < s := hs
  have hr : q+s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith⟩
  have hu := improves g i hd hp he hz (Ioo_subset_Icc_self hq) hr (by linarith)
  rw [add_sub_cancel_left] at hu
  rw [smul_eq_mul,le_inv_mul_iff₀ hs']
  exact hu

end RenewableSelfRevision.Tenure
