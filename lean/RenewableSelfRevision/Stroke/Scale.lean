import RenewableSelfRevision.Stroke.Infimum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scale limits valid at zero prices too. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {p : ℕ → ℕ} {u k : ℕ → ℝ} {l K : ℝ}

def scaled (p : ℕ → ℕ) (u : ℕ → ℝ) (l : ℝ) :=
  Tendsto (fun n => (p n:ℝ)*u n) atTop (𝓝 l)

theorem shrink (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    Tendsto u atTop (𝓝 0) := by
  have hh := (show Tendsto _ _ _ from hu).div_atTop (tendsto_natCast_atTop_atTop.comp hp)
  refine hh.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem first {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    scaled p (fun n => f (u n) - f 0) (l*a) := by
  have hc := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp (shrink hp hu)
  rw [dslope_same,hf.deriv] at hc
  unfold scaled at *
  refine (hu.mul hc).congr fun n => ?_
  simp only [Function.comp_apply,mul_assoc]
  have h := sub_smul_dslope f 0 (u n)
  rw [sub_zero,smul_eq_mul] at h
  rw [h]

theorem scaled_sin (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    scaled p (fun n => sin (u n)) l := by
  simpa only [cos_zero,mul_one,sin_zero,sub_zero] using first (hasDerivAt_sin 0) hp hu

theorem scaled_sinh (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    scaled p (fun n => sinh (u n)) l := by
  simpa only [cosh_zero,mul_one,sinh_zero,sub_zero] using first (hasDerivAt_sinh 0) hp hu

theorem ratio_derivative : HasDerivAt (ratio ρ) (-ρ.val) 0 := by
  have h1 := ((hasDerivAt_cosh 0).sub ((hasDerivAt_sinh 0).const_mul ρ.val)).div_const 2
  have h2 := ((hasDerivAt_cosh 0).add ((hasDerivAt_sinh 0).const_mul ρ.val)).div_const 2
  have h := (h1.div h2 (rpos ρ 0).ne').sqrt (div_pos (lpos ρ 0) (rpos ρ 0)).ne'
  convert h using 1
  norm_num
  ring

theorem scaled_ratio (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    scaled p (fun n => ratio ρ (u n)-1) (l*(-ρ.val)) := by
  have he : ratio ρ 0 = 1 := by norm_num [ratio,left,right]
  simpa only [he] using first (ratio_derivative ρ) hp hu

theorem scaled_cos (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    scaled p (fun n => cos (u n)-1) 0 := by
  simpa only [sin_zero,neg_zero,mul_zero,cos_zero] using first (hasDerivAt_cos 0) hp hu

theorem scaled_add (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    Tendsto (fun n => ((p n:ℝ)+1)*u n) atTop (𝓝 l) := by
  simpa only [add_mul,one_mul,add_zero] using
    (show Tendsto _ _ _ from hu).add (shrink hp hu)

end RenewableSelfRevision.Stroke
