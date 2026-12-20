import RenewableSelfRevision.HistoricalSignalAudit.Occupation

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Occupation
open Real Set Filter Topology Finset HistoricalInformation
open Predictor Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Operator Classical
variable {S : Type} [Fintype S] {Q : Matrix S S ℝ} {a : ℝ} {j : S → ℝ}

theorem finite (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) (i k : S) :
    IntegrableOn (fun t => flow Q t i k) (Ioi 0) := by
  by_contra hn
  have he := occupation hq ha hp hj hs i k
  rw [integral_undef hn] at he
  have hh := discrete hq ha hp hj hs i k
  have hz (n : ℕ) : (Step Q a ^ n) i k = 0 := by
    have hu := hh.summable.le_tsum n (fun n _ => mul_nonneg (inv_nonneg.mpr ha.le)
      ((hp.pow n).nn i k))
    rw [hh.tsum_eq,←he] at hu
    exact le_antisymm (nonpos_of_mul_nonpos_right hu (inv_pos.mpr ha)) ((hp.pow n).nn _ _)
  have h (t) : flow Q t i k = 0 := by
    have hu := entry ha Q i k t
    simp_rw [hz,mul_zero] at hu
    exact hu.unique hasSum_zero
  apply hn
  simp_rw [h]
  exact integrableOn_zero

theorem reward (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) (i : S) (v : S → ℝ) :
    IntegrableOn (fun t => (flow Q t *ᵥ v) i) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (flow Q t *ᵥ v) i) = ((-Q)⁻¹ *ᵥ v) i := by
  have hi (k : S) (_ : k ∈ Finset.univ) : IntegrableOn
      (fun t => flow Q t i k * v k) (Ioi 0) :=
    (finite hq ha hp hj hs i k).mul_const _
  refine ⟨integrable_finset_sum _ hi,?_⟩
  change (∫ t in Ioi (0 : ℝ),∑ k,flow Q t i k * v k) = _
  rw [integral_finset_sum Finset.univ hi]
  simp only [integral_mul_const,occupation hq ha hp hj hs]
  rfl

theorem computed (hq : IsUnit (-Q).det) (hk : Killed Q) (i : S) (v : S → ℝ) :
    IntegrableOn (fun t => (flow Q t *ᵥ v) i) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (flow Q t *ᵥ v) i) = ((-Q)⁻¹ *ᵥ v) i := by
  let r := ‖Q‖ + 1
  have hr : 0 < r := by unfold r;positivity
  have hp := hk.uniform hr (fun k => (diagonal_le _ _).trans (lt_add_one _).le)
  refine reward hq hr hp ?_ rfl i v
  intro k
  simp only [mulVec,dotProduct,mul_one,Matrix.neg_apply,sum_neg_distrib]
  exact neg_nonneg.mpr (hk.rows k)

end RenewableSelfRevision.HistoricalSignalAudit.Occupation
