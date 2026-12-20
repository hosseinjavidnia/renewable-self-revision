import RenewableSelfRevision.Nonlinear.Stability

/-! Error of each left-sampled drift integral. The comparison uses the
modulus of the exact trajectory, which is independent of the mesh. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {Δ ω d : ℝ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ} {v : Path κ T} {x : κ → ℝ}

theorem integ_diff (hb : Continuous b) (v : Path κ T) (s r : Time T) :
    integ b v r = integ b v s + ∫ u in s.val..r.val, b (extend v u) := by
  have hf : Continuous (fun u => b (extend v u)) := hb.comp (extend v).continuous
  rw [integ_apply _ _ hb,integ_apply _ _ hb,integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

namespace Euler
variable (h : Euler n b t q z y) {j : ℕ}
include h

theorem quadrature (hb : LipschitzWith K b) (hm : Mesh n t q Δ) (hj : j < n)
    (hv : Osc v Δ ω) (hd : dist (y (q j)) (v (t (q j))) + ω ≤ d) :
    dist (driftSum b t q y (j+1)) (integ b v (t (j+1))) ≤
      dist (driftSum b t q y j) (integ b v (t j)) + stepSize t j * (K * d) := by
  rw [driftSum,integ_diff hb.continuous _ (t j)]
  refine (dist_add_add_le ..).trans (add_le_add le_rfl ?_)
  have hf : Continuous (fun u => b (extend v u)) := hb.continuous.comp (extend v).continuous
  have he : (t j).val ≤ (t (j+1)).val := h.mono j hj
  rw [dist_eq_norm_sub,stepSize,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),mul_comm]
  refine le_trans (norm_integral_le_of_norm_le_const (C:=(K:ℝ)*d) ?_)
    (by rw [abs_of_nonneg (sub_nonneg.mpr he)])
  intro u hu
  rw [uIoc_of_le he] at hu
  have hu' : u ∈ Icc 0 T :=
    ⟨(t j).property.1.trans hu.1.le,hu.2.trans (t (j+1)).property.2⟩
  let s : Time T := ⟨u,hu'⟩
  have hs := hv _ _ (h.mesh_distance hm hj s hu.1.le hu.2)
  rw [← dist_eq_norm_sub,extend_mem _ _ hu']
  refine (hb.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  exact (dist_triangle _ (v (t (q j))) _).trans ((add_le_add le_rfl hs).trans hd)

end Euler
end RenewableSelfRevision.Nonlinear
