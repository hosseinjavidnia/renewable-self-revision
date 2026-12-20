import RenewableSelfRevision.Nonlinear.Integral

/-! Conjugate Picard iteration by a deterministic exponential weight.
The contraction factor is 1/2 for every finite time window. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {K : ℝ≥0}
  {b : (κ → ℝ) → (κ → ℝ)} (x : κ → ℝ) (w y z : Path κ T)

def rate (K : ℝ≥0) : ℝ := 4*(K:ℝ)+1

theorem rate_pos (K : ℝ≥0) : 0 < rate K := by unfold rate; positivity

theorem growth (K : ℝ≥0) {s t : ℝ} (h : s ≤ t) {d : ℝ} (hd : 0 ≤ d) :
    (∫ r in (0:ℝ)..s, K * (exp (rate K*r)*d)) ≤ exp (rate K*t)*d/4 := by
  have hc := rate_pos K
  rw [integral_const_mul,integral_mul_const,integral_comp_mul_left exp hc.ne',integral_exp,
    mul_zero,exp_zero,smul_eq_mul]
  have he : exp (rate K*s)-1 ≤ exp (rate K*t) :=
    (sub_le_self _ one_pos.le).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc.le))
  calc
    _ ≤ (K:ℝ)*( (rate K)⁻¹*exp (rate K*t)*d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (inv_pos.mpr hc).le) hd) K.coe_nonneg
    _ = (K/rate K)*(exp (rate K*t)*d) := by ring
    _ ≤ (1/4)*(exp (rate K*t)*d) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hc).mpr (by unfold rate; linarith)) (by positivity)
    _ = _ := by ring

theorem integ_stretch (hb : LipschitzWith K b) (s t : Time T) (hs : s ≤ t) :
    dist (integ b (stretch y (rate K)) s) (integ b (stretch z (rate K)) s) ≤
      exp (rate K*t.val)*dist y z/4 := by
  rw [dist_eq_norm_sub,integ_apply _ _ hb.continuous,integ_apply _ _ hb.continuous,
    ← integral_sub (f:=fun r => b (extend (stretch y (rate K)) r))
      (g:=fun r => b (extend (stretch z (rate K)) r))
      ((hb.continuous.comp (extend _).continuous).intervalIntegrable _ _)
      ((hb.continuous.comp (extend _).continuous).intervalIntegrable _ _)]
  refine le_trans ?_ (growth K (s:=s.val) (t:=t.val) hs dist_nonneg)
  refine norm_integral_le_of_norm_le s.property.1 (Filter.Eventually.of_forall fun r hr => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have he : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans s.property.2⟩
  rw [← dist_eq_norm_sub,extend_mem _ _ he,extend_mem _ _ he]
  refine (hb.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [stretch_point]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (exp_pos _).le

def conjugate (K : ℝ≥0) (b : (κ → ℝ) → (κ → ℝ)) (x : κ → ℝ) (w y : Path κ T) :=
  stretch (picard b x w (stretch y (rate K))) (-(rate K))

theorem contracting (hb : LipschitzWith K b) :
    ContractingWith (1/2) (conjugate K b x w) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have hc := rate_pos K
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
  have h := reflect_dist x (center w+integ b (stretch y (rate K)))
    (v:=center w+integ b (stretch z (rate K))) x t (δ:=exp (rate K*t.val)*dist y z/4)
    (fun s hs => by
      simp only [ContinuousMap.add_apply,dist_add_left]
      exact integ_stretch y z hb s t hs)
  rw [dist_self,zero_add] at h
  rw [conjugate,conjugate,stretch_point,neg_mul,exp_neg]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr (exp_pos _)).le).trans_eq ?_
  push_cast
  field_simp
  ring

end RenewableSelfRevision.Nonlinear
