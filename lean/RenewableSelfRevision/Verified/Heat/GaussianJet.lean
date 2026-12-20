import RenewableSelfRevision.Verified.Heat.Segment
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Differentiated Gaussian kernels for variance v and mean x. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real

def kernel (v x y : ℝ) := (√(2*π*v))⁻¹ * exp (-(y-x)^2/(2*v))
def slope (v x y : ℝ) := (y-x)/v * kernel v x y
def curve (v x y : ℝ) := (((y-x)^2/v-1)/v) * kernel v x y

theorem kernel_eq {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    kernel v x y = gaussianPDFReal x v.toNNReal y := by
  simp [kernel,gaussianPDFReal,Real.coe_toNNReal _ hv.le]

theorem kernel_x {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    HasDerivAt (fun z => kernel v z y) (slope v x y) x := by
  have hh := ((((hasDerivAt_id' x).const_sub y).fun_pow 2).neg.div_const (2*v)).exp
  convert hh.const_mul (√(2*π*v))⁻¹ using 1
  unfold slope kernel
  simp only [Pi.neg_apply]
  push_cast
  field_simp

theorem slope_x {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    HasDerivAt (fun z => slope v z y) (curve v x y) x := by
  have hh := ((hasDerivAt_id' x).const_sub y).div_const v
  convert hh.mul (kernel_x hv x y) using 1
  unfold curve slope
  field_simp
  ring

theorem kernel_v {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    HasDerivAt (fun w => kernel w x y) ((2:ℝ)⁻¹ * curve v x y) v := by
  have hp : 0 < 2*π*v := by positivity
  have hh := (((hasDerivAt_id' v).const_mul (2*π)).sqrt hp.ne').inv (by positivity)
  have he := ((hasDerivAt_const v (-(y-x)^2)).div
    ((hasDerivAt_id' v).const_mul 2) (by positivity)).exp
  convert hh.mul he using 1
  unfold curve kernel
  have hs : 0 < √(2*π*v) := by positivity
  simp only [Pi.inv_apply,Pi.div_apply]
  have heq := Real.sq_sqrt hp.le
  generalize √(2*π*v) = r at heq hs ⊢
  field_simp
  rw [heq]
  ring

def majorant (v M y : ℝ) := ((8*v+5)/(v/2) * (√(2*π*(v/2)))⁻¹ * exp (M^2/(8*v))) *
  exp (-(1/(16*v))*y^2)

theorem majorant_integrable {v : ℝ} (hv : 0 < v) (M : ℝ) :
    Integrable (majorant v M) :=
  (integrable_exp_neg_mul_sq (show 0 < 1 / (16*v) by positivity)).const_mul _

end RenewableSelfRevision.Neumann

