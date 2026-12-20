import RenewableSelfRevision.HistoricalFieldForward.Recover
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
open Wave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shift (i : ι) (s : ℝ) (y : ι → ℝ) := y + Pi.single i s

theorem shift_test (i : ι) (s : ℝ) (y ξ : ι → ℝ) :
    W ξ (y - Pi.single i s) = W ξ y * wave (ξ i) (-s) := by
  have he (j) : wave (ξ j) ((y - Pi.single i s : ι → ℝ) j) =
      wave (ξ j) (y j) * wave (ξ j) (-(Pi.single i s : ι → ℝ) j) := by
    simp only [wave,Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_neg,← Complex.exp_add]
    congr 1;ring
  unfold W
  simp_rw [he,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,wave]
  simp

theorem shift_integral (i : ι) (s : ℝ) (ξ : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ y, f (shift i s y) • W ξ y) = FT f ξ * wave (ξ i) (-s) := by
  rw [← integral_sub_right_eq_self (fun y => f (shift i s y) • W ξ y) (Pi.single i s),
    FT,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [shift,sub_add_cancel,shift_test,smul_mul_assoc])

theorem shift_derivative (u : ℝ) :
    HasDerivAt (fun s => wave u (-s)) (-(u:ℂ)*Complex.I) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).neg.ofReal_comp).const_mul (u:ℂ)).mul_const Complex.I).cexp
  simpa [wave] using h

end PDE

end RenewableSelfRevision.HistoricalFieldForward
