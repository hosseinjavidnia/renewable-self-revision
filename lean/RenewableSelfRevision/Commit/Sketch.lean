import RenewableSelfRevision.Latches.Schedule
import RenewableSelfRevision.Learning.AFM
import RenewableSelfRevision.Learning.Gate
import RenewableSelfRevision.Learning.Witness
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

abbrev V := EuclideanSpace ℝ Bool
def pair (x y : ℝ) : V := WithLp.toLp 2 (fun i => if i then y else x)

@[simp] theorem first (x y : ℝ) : pair x y false = x := rfl
@[simp] theorem second (x y : ℝ) : pair x y true = y := rfl

theorem pair_eq (x : V) : pair (x false) (x true) = x := by ext i;cases i <;>rfl

def P : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => pair 0 (x true)
    map_add' := by intro x y;ext i;cases i <;> simp
    map_smul' := by intro r x;ext i;cases i <;> simp }

def A : V →L[ℝ] V := 1
def Q : V →L[ℝ] V := A-P
def sketch (a : ℝ) : V →L[ℝ] ℝ := a • EuclideanSpace.proj false

@[simp] theorem avail (x : V) : A x = x := rfl
@[simp] theorem left (x : V) : P x false = 0 := rfl
@[simp] theorem right (x : V) : P x true = x true := rfl
@[simp] theorem lock (x : V) : Q x false = x false := by simp [Q]
@[simp] theorem release (x : V) : Q x true = 0 := by simp [Q]

theorem euclid (x y : V) : ⟪x,y⟫ = x false*y false + x true*y true := by
  simp [PiLp.inner_apply]; ring
theorem energy (x : V) : ‖x‖^2 = (x false)^2+(x true)^2 := by
  rw [←real_inner_self_eq_norm_sq,euclid];ring

theorem project : Projector A ∧ Projector P ∧ Projector Q ∧
    ∀ x, P (A x) = P x := by
  refine ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,
    ⟨fun _ => rfl, fun x y => by simp [euclid]⟩,
    ⟨fun x => ?_, fun x y => by simp [euclid]⟩,fun _ => rfl⟩
  ext i; cases i <;> simp

theorem selection {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    0 < w*a^2 ∧
    (∀ x y : V, w*sketch a x*sketch a y = ⟪(w*a^2) • Q x,y⟫) ∧
    (∀ x : V, sketch a x = 0 ↔ P x = x) ∧
    (∀ x : V, Q x = x ↔ ∃ z : ℝ, x = z • pair 1 0) := by
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x y
    rw [real_inner_smul_left,euclid];simp [sketch];ring
  · intro x
    have hh : sketch a x = 0 ↔ x false = 0 := mul_eq_zero.trans
      (or_iff_right ha.ne')
    rw [hh]
    constructor
    · intro h;ext i;cases i <;>simp [h]
    intro h;exact (congrArg (fun y : V => y false) h).symm
  intro x
  constructor
  · intro h
    refine ⟨x false,?_⟩
    have hh := congrArg (fun y : V => y true) h
    simp at hh
    ext i;cases i <;>simp [←hh]
  rintro ⟨z,rfl⟩
  ext i;cases i <;>simp

def behaviour (C h t : ℝ) (x : V) := 2*C*repair (x false) h t-1

theorem row {C h t : ℝ} {x : V} (hx : 0 < x false) (hh : 0 ≤ h)
    (ht : 0 < t) (hC : 0 < C) :
    ∃ a > (0:ℝ), HasFDerivAt (behaviour C h t) (sketch a) x := by
  obtain ⟨a,ha,hd⟩ := protected_row hx hh ht hC
  refine ⟨a,ha,?_⟩
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj false
  have he := hd.hasFDerivAt.comp x L.hasFDerivAt
  convert he using 1
  ext z; simp [sketch,L,mul_comm]

end RenewableSelfRevision.Commit
