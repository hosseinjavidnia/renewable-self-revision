import RenewableSelfRevision.Airy.Comparison

/-! Conjugate the reflected generator pointwise. Replacing ai(t) by
ai(t)−ηt adds a nonnegative ηt² remainder, and at its only possible
zero the unperturbed profile is strictly positive. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

def argument (a k c x : ℝ) := k*(a-x)-c
def profile (η t : ℝ) := ai t - η*t
def envelope (ℓ z x : ℝ) := exp (ℓ*x^2/2 - (ℓ+z)*x)
def wave (a k c η x : ℝ) := profile η (argument a k c x)
def wave' (a k c η x : ℝ) := -k * (ai' (argument a k c x) - η)
def wave'' (a k c x : ℝ) := k^2*argument a k c x*ai (argument a k c x)

variable (ℓ z a k c η s x : ℝ)

theorem d_argument : HasDerivAt (argument a k c) (-k) x := by
  refine ((((hasDerivAt_id' x).const_sub a).const_mul k).sub_const c).congr_deriv ?_
  ring

theorem d_envelope : HasDerivAt (envelope ℓ z) (-drive ℓ z x * envelope ℓ z x) x := by
  refine (((((hasDerivAt_pow 2 x).const_mul ℓ).div_const 2).sub
    ((hasDerivAt_id' x).const_mul (ℓ+z))).exp).congr_deriv ?_
  unfold drive envelope
  simp only [Pi.sub_apply]; push_cast
  ring

theorem d_wave : HasDerivAt (wave a k c η) (wave' a k c η x) x := by
  have hd := d_argument a k c x
  refine (((dai _).comp x hd).sub (hd.const_mul η)).congr_deriv ?_
  unfold wave'
  ring

theorem d_wave' : HasDerivAt (wave' a k c η) (wave'' a k c x) x := by
  refine ((((dai' _).comp x (d_argument a k c x)).sub_const η).const_mul (-k)).congr_deriv ?_
  unfold wave''
  ring

theorem d_drive : HasDerivAt (drive ℓ z) (-ℓ) x := by
  refine ((((hasDerivAt_id' x).const_sub 1).const_mul ℓ).add_const z).congr_deriv ?_
  ring

def trial : Test where
  f x := envelope ℓ z x * wave a k c η x
  p x := envelope ℓ z x * (wave' a k c η x - drive ℓ z x * wave a k c η x)
  q x := envelope ℓ z x * (wave'' a k c x - 2*drive ℓ z x * wave' a k c η x +
    ((drive ℓ z x)^2+ℓ)*wave a k c η x)
  first x := by
    refine ((d_envelope ℓ z x).mul (d_wave a k c η x)).congr_deriv ?_
    ring
  second x := by
    refine ((d_envelope ℓ z x).mul ((d_wave' a k c η x).sub
      ((d_drive ℓ z x).mul (d_wave a k c η x)))).congr_deriv ?_
    simp only [Pi.sub_apply,Pi.mul_apply]; ring
  smooth := by
    have hc := ai_continuous
    have he := ai'_continuous
    unfold envelope wave wave' wave'' profile argument drive
    fun_prop

def eigenShift (ℓ z a k c s : ℝ) := -z^2/2 - z*(ℓ*(1-a)) - k^2*c/2 + s

theorem conjugate (hk : k^3 = 2*ℓ*z) :
    (trial ℓ z a k c η).G (drive ℓ z) (eigenShift ℓ z a k c s) x =
      envelope ℓ z x/2 * (η*(k*argument a k c x)^2 +
        (ℓ-(ℓ*(1-x))^2-2*s)*wave a k c η x) := by
  have hw : wave'' a k c x = η*(k*argument a k c x)^2 +
      ((2*ℓ*z)*(a-x)-k^2*c)*wave a k c η x := by
    rw [← hk]
    unfold wave'' wave profile argument
    ring
  simp only [Test.G,trial,hw,eigenShift,drive]
  ring

theorem envelope_pos : 0 < envelope ℓ z x := exp_pos _

end RenewableSelfRevision.Airy
