import RenewableSelfRevision.CountAudit.Records
import RenewableSelfRevision.Counting.Scores

/-! Payment of a first-event attempt after exactly n unmarked continuing
steps. A failed trial contributes zero to this probability, not a refund. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Changes
open Renewal Matrix Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype S] {U : Matrix S S ℝ} {μ : Measure Ω} {u : S → ℝ}
  {X : ℕ → Ω → S} {k : Kernel S S} {waiting : ℕ → Set Ω}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem flux_eq (n : ℕ) (g : S → ℝ) :
    Hit.flux U g n = U^n *ᵥ g := by
  induction n with
  | zero => simp [Hit.flux]
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,←ih]
    rfl

theorem first_event (h : Observed μ X waiting k U u)
    (V : Matrix S S ℝ) (hp : ∀ i j, 0 ≤ V i j) (n : ℕ) (J : Set Ω)
    (hv : μ (J ∩ waiting n) = ∫⁻ ω in waiting n, ENNReal.ofReal (markedRow V (X n ω)) ∂μ) :
    μ (J ∩ waiting n) = ENNReal.ofReal (finish u (U^n * V)) := by
  have hh : 0 ≤ markedRow V := fun i => Finset.sum_nonneg fun j _ => hp i j
  rw [one_date h.start n (c:=fun i => ENNReal.ofReal (markedRow V i)) (measurable_of_countable _) hv,
    measure_row (vec_nn U u h.nn h.pos n) (atom_step h.nn h.pos h.atom h.init n) (markedRow V) hh]
  congr 1
  unfold finish
  rw [←vecMul_vecMul]
  change ((u ᵥ* U^n) ⬝ᵥ markedRow V) = ∑ j, ((u ᵥ* U^n) ᵥ* V) j
  simp only [markedRow,vecMul,dotProduct]
  conv_rhs => rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]

end RenewableSelfRevision.Counting.Changes
