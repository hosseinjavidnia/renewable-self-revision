import RenewableSelfRevision.Counting.Launch

/-! Conditional on n clock ticks, classify paths by the transition
on which the first counted exit occurs. Summing over the Poisson clock
gives the previous continuous law. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Matrix Predictor
open scoped Matrix.Norms.Operator Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Matrix A A ℝ) (B : Matrix A S ℝ) {t : ℝ}
variable (a : ℝ)
local instance (priority := high) sumDec : DecidableEq (A ⊕ S) :=
  fun _ _ => Classical.propDecidable _

theorem incomplete (n : ℕ) :
    upperLeft (Step (generator Q B) a ^ n) = Step Q a ^ n := by
  induction n with
  | zero =>
    ext i j
    simp [upperLeft_apply,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,pow_succ, Step, mul_add, Matrix.mul_smul, mul_one, map_add, map_smul,
      left_step, ← Step, ih]
    conv_rhs => rhs; rw [Step]
    rw [mul_add,mul_one,Matrix.mul_smul]

theorem by_jump (n : ℕ) :
    upperRight (Step (generator Q B) a ^ n) =
      ∑ i ∈ Finset.range n, Step Q a ^ i * (a⁻¹ • B) := by
  induction n with
  | zero =>
    ext i j
    simp [upperRight_apply]
  | succ n ih =>
    rw [pow_succ, Step, mul_add, Matrix.mul_smul, mul_one, map_add, map_smul,
      right_step, ← Step, ih, incomplete, Finset.sum_range_succ, Matrix.mul_smul]

variable (L : Matrix S A ℝ)
def compiled : Matrix (A ⊕ S) (A ⊕ S) ℝ →L[ℝ] Matrix S S ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => L * upperRight X
    map_add' := by intros; simp only [map_add,Matrix.mul_add]
    map_smul' := by intros; simp only [map_smul,Matrix.mul_smul,RingHom.id_apply] }

theorem by_clock (ha : 0 < a) (ht : 0 ≤ t) :
    HasSum (fun n => poisson (a*t) n •
      (L * ∑ i ∈ Finset.range n, Step Q a ^ i * (a⁻¹ • B)))
      (L * ∫ s in (0:ℝ)..t, flow Q s * B) := by
  rw [← by_deadline _ _ _ ht]
  have hs := (uniformization (generator Q B) ha t).map (compiled L) (compiled L).continuous
  refine hs.congr_fun (fun n => ?_)
  rw [Function.comp_apply,map_smul,← by_jump]
  rfl

end RenewableSelfRevision.Counting
