import RenewableSelfRevision.HistoricalFieldForward.Transport
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
open Wave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open HistoricalFieldAudit (Mode)
variable {m : ι → Mode} {c : ι → ℝ} {q h : Data ι} {D U DD : ι → Data ι}
    (J : Jet m c q h D U DD)
include J

theorem Jet.operator (ξ : ι → ℝ) :
    FT (op m D DD h) ξ = FT h ξ +
      ∫ y, q y • (W ξ y * ∑ j, Wave.gen (m j) (c j) (y j) (ξ j)) := by
  have he : FT (op m D DD h) ξ = FT h ξ + ∑ j, FT (divergence m D DD j) ξ := by
    unfold FT op
    simp_rw [add_smul,Finset.sum_smul]
    have hi (j : ι) (_ : j ∈ Finset.univ) := finite (J.div j) ξ
    rw [integral_add (finite J.rate ξ) (integrable_finset_sum _ hi),integral_finset_sum _ hi]
  have hi (j : ι) (_ : j ∈ Finset.univ) := J.term_int ξ j
  simp_rw [he,J.coordinate,Finset.mul_sum,Finset.smul_sum]
  exact congrArg (FT h ξ + ·) (integral_finset_sum _ hi).symm

end PDE

end RenewableSelfRevision.HistoricalFieldForward
