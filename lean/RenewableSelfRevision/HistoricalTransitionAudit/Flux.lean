import RenewableSelfRevision.HistoricalSignalAudit.Rewards
import RenewableSelfRevision.HistoricalDynamics.Phase
import Mathlib.Data.Matrix.Block

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Flux
open Predictor Matrix MeasureTheory Set Real Finset HistoricalSignalAudit.Occupation
open scoped Matrix Matrix.Norms.Operator Classical
variable {S Y : Type} [Fintype S] [Fintype Y]
    (G : Matrix S S ℝ) (B : Matrix S Y ℝ)

def extended := Matrix.fromBlocks G B (0 : Matrix Y S ℝ) 0

local instance classicalSum : DecidableEq (S ⊕ Y) := Classical.typeDecidableEq _

theorem powered (n : ℕ) (i j : S) :
    (Step (extended G B) 1 ^ n) (.inl i) (.inl j) = (Step G 1 ^ n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
    simp only [ih]
    simp [Step,extended,Matrix.one_apply]

theorem unresolved (t : ℝ) (i j : S) :
    flow (extended G B) t (.inl i) (.inl j) = flow G t i j := by
  have he := entry (a:=1) zero_lt_one (extended G B) (.inl i) (.inl j) t
  refine he.unique ((entry (a:=1) zero_lt_one G i j t).congr_fun ?_)
  intro n
  exact congrArg (poisson (1*t) n * ·) (powered G B n i j)

theorem derivative (t : ℝ) (i : S) (y : Y) :
    HasDerivAt (fun u => flow (extended G B) u (.inl i) (.inr y))
      ((flow G t * B) i y) t := by
  let L : Matrix (S ⊕ Y) (S ⊕ Y) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun M => M (.inl i) (.inr y)
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  have hd : HasDerivAt (fun u => flow (extended G B) u (.inl i) (.inr y))
      ((flow (extended G B) t * extended G B) (.inl i) (.inr y)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (forward (extended G B) t)
  rw [Matrix.mul_apply,Fintype.sum_sum_type] at hd
  simp only [unresolved] at hd
  simpa only [extended,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
    mul_zero,sum_const_zero,add_zero,Matrix.mul_apply] using hd

omit [Fintype Y] in
theorem continuous (i : S) (y : Y) : Continuous (fun t => (flow G t * B) i y) := by
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  fun_prop

theorem deadline (T : ℝ) (i : S) (y : Y) :
    flow (extended G B) T (.inl i) (.inr y) = ∫ t in (0:ℝ)..T,(flow G t * B) i y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative G B t i y)
      ((continuous G B i y).intervalIntegrable _ _),flow_zero]
  simp

theorem scores (T : ℝ) (i : S) (r : Y → ℝ) :
    (∑ y,flow (extended G B) T (.inl i) (.inr y)*r y) =
      ∫ t in (0:ℝ)..T,(flow G t *ᵥ (B *ᵥ r)) i := by
  simp_rw [deadline,←intervalIntegral.integral_mul_const,mulVec_mulVec]
  rw [←intervalIntegral.integral_finset_sum (f:=fun y t => (flow G t * B) i y * r y) (fun y _ =>
    ((continuous G B i y).mul continuous_const).intervalIntegrable _ _)]
  rfl

end RenewableSelfRevision.HistoricalTransitionAudit.Flux
