import RenewableSelfRevision.Multiplier.Optimize
import RenewableSelfRevision.Robin.Bounds
import RenewableSelfRevision.RobinPass.Formula

/-!
# Actual Gaussian coordinates for one critical line

Rows of the driver give vectors for the resource and the priced marks.
Their norms and inner products are precisely the variance and drift
quantities in the pressure identity.
-/

noncomputable section
namespace RenewableSelfRevision.Multiplier
open Robin Wiener Coefficient Service Upper Set
open scoped Classical InnerProductSpace

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (P : E →L[ℝ] V)

def coefficients : (E →L[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun g := WithLp.toLp 2 (fun i => g (D (Pi.single i 1)))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

abbrev prices := (coefficients D).comp (priceMap P)
abbrev resource := coefficients D ((ContinuousLinearMap.proj ()).comp R)

def explainedFraction := fraction (prices D P) (resource R D)

theorem explained_range : explainedFraction R D P ∈ Icc (0:ℝ) 1 :=
  fraction_range _ _

theorem coefficients_norm (g : E →L[ℝ] ℝ) :
    ‖coefficients D g‖^2 = (energy D g:ℝ) := by
  rw [EuclideanSpace.norm_sq_eq,energy_real]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem prices_norm (z : V) : ‖prices D P z‖^2 = (energy D (priceMap P z):ℝ) :=
  coefficients_norm D (priceMap P z)

theorem resource_norm : ‖resource R D‖^2 = RobinPass.variance R D :=
  coefficients_norm D ((ContinuousLinearMap.proj ()).comp R)

theorem coefficients_inner (g h : E →L[ℝ] ℝ) :
    ⟪coefficients D h, coefficients D g⟫_ℝ = h (drift D g) := by
  rw [PiLp.inner_apply,drift_eval]
  rfl

theorem resource_inner (z : V) :
    ⟪resource R D, prices D P z⟫_ℝ = R (drift D (priceMap P z)) () :=
  coefficients_inner D (priceMap P z) ((ContinuousLinearMap.proj ()).comp R)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem pressure_gain (hv : 0 < RobinPass.variance R D) (z : V) :
    -fullPressure R (box Unit) D (priceMap P z) = gain (prices D P) (resource R D) z := by
  rw [RobinPass.unit_formula R D _ eigen upper_bound lower_bound hv,
    gain,score,resource_norm,resource_inner,prices_norm]
  ring

theorem pressure_optimum (hv : 0 < RobinPass.variance R D) :
    -(⨅ z, fullPressure R (box Unit) D (priceMap P z)) =
      RobinPass.variance R D / 2 * K (explainedFraction R D P) := by
  have hn : 0 < ‖resource R D‖^2 := by rwa [resource_norm]
  rw [optimum_sup R D P box_geometry]
  simp_rw [pressure_gain R D P hv]
  rw [optimum_eq _ _ hn,optimum,resource_norm]
  rfl

theorem interval_optimum (hv : 0 < RobinPass.variance R D) {w : ℝ} (hw : 0 < w) :
    -(⨅ z, fullPressure R (RobinPass.interval w) D (priceMap P z)) =
      RobinPass.variance R D / 2 * K (explainedFraction R D P) / w^2 := by
  rw [RobinPass.interval,optimum_scale R D P box_geometry hw,← neg_div,pressure_optimum R D P hv]

end RenewableSelfRevision.Multiplier

