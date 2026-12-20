import RenewableSelfRevision.Kinetic.Integrand

/-! A uniformly contracting integral map relative to a Poisson clock of
rate c. No time continuity of the generator is required. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c t : ℝ} {Q : ℝ → Mat S}
    (d : Bool) (hab : a ≤ b) (h : Bounded Q c)

def sweep (d : Bool) (hab : a ≤ b) (h : Bounded Q c) (f : Path S a b) : Path S a b where
  toFun x := (scale d a b c x.val)⁻¹ • (1 +
    ∫ u in start d a x.val..stop d b x.val, density d a b c Q (extend hab f) u)
  continuous_toFun := by
    refine (((scale_continuous d a b c).comp continuous_subtype_val).inv₀
      (fun x => (scale_pos d a b c x.val).ne')).smul (continuous_const.add ?_)
    have hi := density_integrable d a b h (extend hab f).continuous
    cases d
    · simp only [start,stop,Bool.false_eq_true,↓reduceIte,integral_symm b]
      exact ((continuous_primitive hi b).comp continuous_subtype_val).neg
    exact (continuous_primitive hi a).comp continuous_subtype_val

theorem sweep_apply (f : Path S a b) (x : Icc a b) :
    sweep d hab h f x = (scale d a b c x.val)⁻¹ • (1 +
      ∫ u in start d a x.val..stop d b x.val, density d a b c Q (extend hab f) u) := rfl

include h in
theorem density_distance (f g : Path S a b) (x : ℝ) :
    ‖density d a b c Q (extend hab f) x - density d a b c Q (extend hab g) x‖ ≤
      stepSize d a b c x * dist f g := by
  have hn : 0 ≤ stepSize d a b c x := mul_nonneg h.pos.le (scale_pos d a b c x).le
  unfold density
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ((mix_distance d (h.uniform x)).trans ?_) hn
  rw [←dist_eq_norm_sub]
  exact ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) (projIcc a b hab x)

theorem sweep_distance (f g : Path S a b) (x : Icc a b) :
    dist (sweep d hab h f x) (sweep d hab h g x) ≤ (1 - exp (-(c*(b-a)))) * dist f g := by
  have hl := ordered d x.property
  have hn := inv_pos.mpr (scale_pos d a b c x.val)
  rw [sweep_apply,sweep_apply,dist_eq_norm_sub,←smul_sub,add_sub_add_left_eq_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hn,
    ←integral_sub (density_integrable d a b h (extend hab f).continuous _ _)
      (density_integrable d a b h (extend hab g).continuous _ _)]
  have he := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hl
    (Eventually.of_forall fun u _ => density_distance d hab h f g u)
    (((step_continuous d a b c).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const,mass] at he
  refine (mul_le_mul_of_nonneg_left he hn.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (attenuate d h.pos x.property) dist_nonneg

def factor (a b c : ℝ) := (1-exp (-(c*(b-a)))).toNNReal

theorem contracting : ContractingWith (factor a b c) (sweep d hab h) := by
  constructor
  · rw [factor,Real.toNNReal_lt_one]
    exact sub_lt_self _ (exp_pos _)
  refine LipschitzWith.of_dist_le_mul fun f g => (ContinuousMap.dist_le (by positivity)).mpr
    fun x => (sweep_distance d hab h f g x).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

def solution (d : Bool) (hab : a ≤ b) (h : Bounded Q c) : C(ℝ,Mat S) :=
  extend hab (ContractingWith.fixedPoint _ (contracting d hab h))

theorem equation (ht : t ∈ Icc a b) :
    scale d a b c t • solution d hab h t =
      1 + ∫ u in start d a t..stop d b t, density d a b c Q (solution d hab h) u := by
  let f := ContractingWith.fixedPoint _ (contracting d hab h)
  have he : sweep d hab h f = f := ContractingWith.fixedPoint_isFixedPt _
  have hx : solution d hab h t = sweep d hab h f ⟨t,ht⟩ :=
    (extend_mem hab f ht).trans (congrArg (fun z : Path S a b => z ⟨t,ht⟩) he.symm)
  rw [hx,sweep_apply,smul_inv_smul₀ (scale_pos d a b c t).ne']
  rfl

end RenewableSelfRevision.Kinetic
