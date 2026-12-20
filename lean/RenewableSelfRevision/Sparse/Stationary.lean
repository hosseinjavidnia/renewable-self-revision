import RenewableSelfRevision.Sparse.Convex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology
variable {B : ℕ} {k : ℝ}

def denom (B : ℕ) (k : ℝ) :=
  ((B:ℝ)+1)*cos (((B:ℝ)+1)*k)*sin (((B:ℝ)+2)*k) -
    ((B:ℝ)+2)*cos (((B:ℝ)+2)*k)*sin (((B:ℝ)+1)*k)
def inverseSpeed (B : ℕ) (k : ℝ) :=
  sin (((B:ℝ)+2)*k)*sin (((B:ℝ)+1)*k)/denom B k
def bias (x : ℝ) := (1-x^2)/(1+x^2)
def score (B : ℕ) (k : ℝ) :=
  bias (ratio B k) - 2*(sin k / cos k)*inverseSpeed B k

theorem denom_eq (hk : k ∈ domain B) :
    denom B k = speed B k * (sin (((B:ℝ)+2)*k)*sin (((B:ℝ)+1)*k)) := by
  have hp := hk.1
  have h1 := sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2
  have h2 := sin_pos_of_pos_of_lt_pi (lengths hk).2.1.1 (lengths hk).2.1.2
  rw [denom,speed,Robin.beta,Robin.beta]
  generalize sin (((B:ℝ)+1)*k) = s at h1 ⊢
  generalize sin (((B:ℝ)+2)*k) = t at h2 ⊢
  field_simp
  ring

theorem denom_pos (hk : k ∈ domain B) : 0 < denom B k := by
  rw [denom_eq hk]
  exact mul_pos (speed_pos hk) (mul_pos
    (sin_pos_of_pos_of_lt_pi (lengths hk).2.1.1 (lengths hk).2.1.2)
    (sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2))

theorem inverse_eq (hk : k ∈ domain B) : inverseSpeed B k = (speed B k)⁻¹ := by
  have h1 := sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2
  have h2 := sin_pos_of_pos_of_lt_pi (lengths hk).2.1.1 (lengths hk).2.1.2
  rw [inverseSpeed,denom_eq hk,←one_div]
  exact (div_eq_div_iff (mul_pos (speed_pos hk) (mul_pos h2 h1)).ne' (speed_pos hk).ne').mpr (by ring)

theorem inverse_pos (hk : k ∈ domain B) : 0 < inverseSpeed B k := by
  rw [inverse_eq hk]
  exact inv_pos.mpr (speed_pos hk)

theorem weight_strict_deriv (hk : k ∈ domain B) :
    HasStrictDerivAt (weight B) ((B:ℝ)*speed B k) k := by
  have h1 := sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2
  have h2 := sin_pos_of_pos_of_lt_pi (lengths hk).2.1.1 (lengths hk).2.1.2
  have hh : ContDiffAt ℝ 1 (weight B) k := by
    unfold weight ratio
    fun_prop (disch:=positivity)
  rw [←(weight_deriv hk).deriv]
  exact hh.hasStrictDerivAt le_rfl

theorem inverse_rule {f g : ℝ → ℝ} {a b d c : ℝ}
    (h : HasStrictDerivAt f a b) (ha : a ≠ 0) (hh : HasDerivAt (g ∘ f) d b)
    (hc : c = d * a⁻¹) : HasDerivAt g c (f b) := by
  let v := h.localInverse _ _ _ ha
  have hv : HasDerivAt v a⁻¹ (f b) := (h.to_localInverse ha).hasDerivAt
  have he : v (f b) = b := (h.hasStrictFDerivAt_equiv ha).localInverse_apply_image
  have hr : ∀ᶠ z in 𝓝 (f b), f (v z) = z :=
    (h.hasStrictFDerivAt_equiv ha).eventually_right_inverse
  rw [hc]
  refine (hh.comp_of_eq (f b) hv he.symm).congr_of_eventuallyEq ?_
  filter_upwards [hr] with z hz
  simp only [Function.comp_apply,hz]

theorem log_rho_deriv (hB : 0 < B) (hk : k ∈ domain B) :
    HasDerivAt (fun z => log (rho B z))
      ((-sin k/cos k) * ((B:ℝ)*speed B k)⁻¹) (weight B k) := by
  have hn := (mul_pos (show (0:ℝ) < B by positivity) (speed_pos hk)).ne'
  refine inverse_rule (weight_strict_deriv hk) hn ?_ rfl
  refine ((hasDerivAt_cos k).log (cosine_pos hk).ne').congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hk.1 hk.2] with s hs
  exact congrArg log (rho_eq hB hs)

theorem bias_eq (x : ℝ) : bias (exp (-x)) = sinh x / cosh x := by
  rw [bias,sinh_eq,cosh_eq,exp_neg]
  have := exp_pos x
  field_simp

theorem derivative (hB : 0 < B) (hk : k ∈ domain B) :
    HasDerivAt (objective B) ((B:ℝ)*score B k) (weight B k) := by
  have h := (((log_rho_deriv hB hk).const_mul 2).add (cosh_deriv B (weight B k))).const_mul
    ((B:ℝ)^2)
  convert h using 1
  rw [score,inverse_eq hk,←diagonal_eq hB hk,neg_div,bias_eq]
  have := speed_pos hk
  have := cosine_pos hk
  have := cosh_pos (weight B k / B)
  field_simp
  ring

end RenewableSelfRevision.Sparse.Residual
