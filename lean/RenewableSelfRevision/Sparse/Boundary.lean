import RenewableSelfRevision.Sparse.Continuum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology

def normal (k : ℝ) := (k-sin k*cos k)/(2*k)
def wave (k x : ℝ) := sin (k*(1-x)) / √(normal k)
def boundary (k : ℝ) := wave k 0 ^ 2
def gradient (k : ℝ) := ∫ x in (0:ℝ)..1, deriv (wave k) x ^ 2

variable {k : ℝ}

theorem normal_pos (hk : k ∈ Ioo 0 π) : 0 < normal k := by
  have hh := sin_lt (show 0 < 2*k by linarith [hk.1])
  rw [sin_two_mul] at hh
  exact div_pos (by linarith) (by linarith [hk.1])

theorem normal_integral (hp : 0 < k) :
    (∫ x in (0:ℝ)..1, sin (k*(1-x))^2) = normal k := by
  let f := fun x => x/2 + sin (2*(k*(1-x))) / (4*k)
  have he (x : ℝ) : HasDerivAt f (sin (k*(1-x))^2) x := by
    have d := hasDerivAt_id' x
    convert (d.div_const 2).add ((((d.const_sub 1).const_mul k).const_mul 2).sin.div_const (4*k))
      using 1
    rw [sin_sq,cos_sq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [f,sub_self,mul_zero,sin_zero,zero_div,sub_zero,mul_one,zero_add,sin_two_mul,
    normal]
  field_simp
  ring

theorem unit_wave (hk : k ∈ Ioo 0 π) :
    (∫ x in (0:ℝ)..1, wave k x ^ 2) = 1 := by
  simp only [wave,div_pow,sq_sqrt (normal_pos hk).le]
  rw [intervalIntegral.integral_div,normal_integral hk.1,div_self (normal_pos hk).ne']

theorem boundary_eq (hk : k ∈ Ioo 0 π) : boundary k = sin k ^ 2 / normal k := by
  simp [boundary,wave,div_pow,sq_sqrt (normal_pos hk).le]

theorem boundary_iff (hk : k ∈ Ioo 0 π) :
    Robin.beta k = boundary k ↔ equation k = 0 := by
  rw [boundary_eq hk,Robin.beta,div_eq_div_iff
    (sin_pos_of_pos_of_lt_pi hk.1 hk.2).ne' (normal_pos hk).ne']
  have hp := hk.1
  unfold normal equation
  field_simp
  constructor <;> intro h <;> linarith

theorem gradient_eq (hk : k ∈ Ioo 0 π) :
    gradient k = k^2*(1-normal k)/normal k := by
  have h (x : ℝ) : deriv (wave k) x = cos (k*(1-x)) * (k * -1) / √(normal k) :=
    ((((hasDerivAt_id' x).const_sub 1).const_mul k).sin.div_const _).deriv
  have hh : (∫ x in (0:ℝ)..1, cos (k*(1-x))^2) = 1-normal k := by
    rw [←normal_integral hk.1]
    have hi (x : ℝ) : cos (k*(1-x))^2 = 1 - sin (k*(1-x))^2 :=
      by linarith [sin_sq_add_cos_sq (k*(1-x))]
    simp only [hi]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  simp only [gradient,h,div_pow,mul_pow,neg_one_sq,mul_one,sq_sqrt (normal_pos hk).le]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const,hh,mul_comm]

theorem boundary_calculation (hk : k ∈ Ioo 0 π) :
    gradient k + Robin.beta k * boundary k = k^2 := by
  rw [gradient_eq hk,boundary_eq hk,Robin.beta]
  have hp := hk.1
  have hs := sin_pos_of_pos_of_lt_pi hk.1 hk.2
  have hn := normal_pos hk
  field_simp
  unfold normal
  field_simp
  ring

theorem match_cost (hk : k ∈ Ioo (π/2) π) (he : equation k = 0) :
    Robin.beta k = boundary k ∧ gradient k + boundary k^2/2 =
      k^2 - Robin.beta k^2/2 ∧ k^2 - Robin.beta k^2/2 = -continuum (Robin.beta k) := by
  have hh := (boundary_iff (inside hk)).mpr he
  refine ⟨hh,?_,?_⟩
  · have hg := boundary_calculation (inside hk)
    rw [hh] at hg ⊢
    linarith
  rw [value_eq (inside hk),curve]
  ring

end RenewableSelfRevision.Sparse.Residual
