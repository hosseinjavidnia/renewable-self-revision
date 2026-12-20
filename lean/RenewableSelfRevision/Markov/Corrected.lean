import RenewableSelfRevision.Markov.Stationary
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The Poisson correction is performed for every additive coordinate jointly.
The equation includes the displacement from the current origin to the
destination of the offered edge. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset
open scoped Classical InnerProductSpace
variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Law S A) (o : S)

def row (Y : S → A → E) (i : S) := ∑ a, Q.p i a • Y i a
def center (f : S → E) := ∑ i, Q.weight o i • f i
def liftSolve (f : S → E) (i : S) := ∑ j, (Q.solve o (point j) i) • f j
def corrector (f : S → E) (i : S) :=
  Q.liftSolve o f i - Q.center o (Q.liftSolve o f)
def correct (Y : S → A → E) (i : S) (a : A) :=
  Y i a + Q.corrector o (Q.row Y) (Q.dest i a) - Q.corrector o (Q.row Y) i

omit [Fintype S] in
theorem row_inner (Y : S → A → E) (z : E) (i : S) :
    ⟪z, Q.row Y i⟫_ℝ = ∑ a, Q.p i a * ⟪z,Y i a⟫_ℝ := by
  simp only [row,inner_sum,real_inner_smul_right]

theorem center_inner (f : S → E) (z : E) :
    ⟪z, Q.center o f⟫_ℝ = Q.mean o (fun j => ⟪z,f j⟫_ℝ) := by
  simp only [center,inner_sum,real_inner_smul_right,mean_weight]

theorem lift_inner (f : S → E) (z : E) (i : S) :
    ⟪z,Q.liftSolve o f i⟫_ℝ = Q.solve o (fun j => ⟪z,f j⟫_ℝ) i := by
  have hd : (fun j => ⟪z,f j⟫_ℝ) = ∑ j, ⟪z,f j⟫_ℝ • (point j : S → ℝ) := by
    funext j
    simp [sum_apply,point]
  rw [hd,map_sum,sum_apply,liftSolve,inner_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,real_inner_smul_right,
    mul_comm]

theorem corrector_center (f : S → E) : Q.center o (Q.corrector o f) = 0 := by
  simp only [center,corrector,smul_sub,sum_sub_distrib,← sum_smul,Q.weight_sum,one_smul,sub_self]

theorem correct_row (Y : S → A → E) (i : S) :
    Q.row (Q.correct o Y) i = Q.center o (Q.row Y) := by
  apply ext_inner_left ℝ
  intro z
  have h := Q.poisson o (fun j => ⟪z,Q.row Y j⟫_ℝ) i
  simp only [avg] at h
  rw [row_inner,center_inner]
  simp only [correct,corrector,inner_sub_right,inner_add_right]
  simp only [show ∀ x y c d : ℝ, x+(y-d)-(c-d)=x+y-c by
    intros; ring, lift_inner,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,Q.total,one_mul]
  rw [row_inner] at h
  linarith

theorem correct_centered {Y : S → A → E} (h : Q.center o (Q.row Y) = 0) (i : S) :
    Q.row (Q.correct o Y) i = 0 := (Q.correct_row o Y i).trans h

def last (i : S) : List A → S
  | [] => i
  | a::w => last (Q.dest i a) w

def admissible (i : S) : List A → Prop
  | [] => True
  | a::w => 0 < Q.p i a ∧ admissible (Q.dest i a) w

def accumulated (Y : S → A → E) (i : S) : List A → E
  | [] => 0
  | a::w => Y i a + accumulated Y (Q.dest i a) w

theorem telescope (Y : S → A → E) (i : S) (w : List A) :
    Q.accumulated (Q.correct o Y) i w =
    Q.accumulated Y i w + Q.corrector o (Q.row Y) (Q.last i w) - Q.corrector o (Q.row Y) i := by
  induction w generalizing i with
  | nil => simp [accumulated,last]
  | cons a w ih =>
    rw [accumulated,ih,accumulated,last,correct]
    abel

theorem no_endpoint_charge (Y : S → A → E) (i : S) (w : List A) (h : Q.last i w = i) :
    Q.accumulated (Q.correct o Y) i w = Q.accumulated Y i w := by
  rw [telescope,h,add_sub_cancel_right]

end RenewableSelfRevision.Markov.Law
