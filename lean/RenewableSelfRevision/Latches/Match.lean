import RenewableSelfRevision.Latches.Clocks
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open RenewableSelfRevision.Predictor Real
variable {r h k d t : ℝ}

namespace Tank
variable (B : Tank)
def completed (l : Bool) : ℝ := if l then 0 else 1

theorem service (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (d g t : ℝ) :
    NormedSpace.exp ℝ (t • B.dynamics r k h d g)
        (B.outcome completed completed 0) B.startState =
        exp (-(d*t))*repair r h t*repair k h t ∧
    NormedSpace.exp ℝ (t • B.dynamics r k h d g)
        (B.outcome (fun _ => 1) (fun _ => 1) 0) B.startState = vital r k h d t := by
  simp [B.exact hr hk hh,completed,vital,survive,slot,neg_mul]

theorem signed (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (d g t α β : ℝ) :
    let D := B.model r k h d g α β
    baseline D 1 t = 2*vital r k h d t - 1 ∧
    baseline D 2 t = damage r k h d t - 1 ∧
    baseline D 3 t = damage k r h d t - 1 := by
  have hh' (i : Fin 4) : baseline (B.model r k h d g α β) i t =
      NormedSpace.exp ℝ (t • B.dynamics r k h d g) (B.values i) B.startState := rfl
  let a := fun l : Bool => if l then (3:ℝ)/2 else 2
  have hv : B.values 1 = B.outcome (fun _ => 2) (fun _ => 1) (-1) := by
    ext x; rcases x with _|⟨l,u,w⟩ <;> norm_num [values,outcome]
  have hw : B.values 2 = B.outcome a (fun _ => 1) (-1) := by
    ext x; rcases x with _|⟨l,u,w⟩
    · rfl
    change (if l then (1:ℝ)/2 else 1) = a l*1 + (-1)
    cases l <;> norm_num [a]
  have hx : B.values 3 = B.outcome (fun _ => 1) a (-1) := by
    ext x; rcases x with _|⟨l,u,w⟩
    · rfl
    change (if u then (1:ℝ)/2 else 1) = 1*a u + (-1)
    cases u <;> norm_num [a]
  simp only [hh',hv,hw,hx,B.exact hr hk hh,vital,damage,survive,slot,a,if_true,
    Bool.false_eq_true,if_false,neg_mul]
  constructor
  · ring
  constructor <;> ring

end Tank
end RenewableSelfRevision.Latches
