import RenewableSelfRevision.Latches.Closed
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open RenewableSelfRevision.Predictor Real
variable {r h k d t : ℝ}


def slot (r h : ℝ) (a : Bool → ℝ) (i : Bool) (t : ℝ) :=
  if i then repair r h t * a false + noProbeYet r h t * a true else a false

def speed (r h : ℝ) (a : Bool → ℝ) (i : Bool) (t : ℝ) :=
  if i then r*(a false - slot r h a i t) - h * slot r h a i t else 0

theorem slot_zero (hr : 0 < r) (hh : 0 < h) (a : Bool → ℝ) (i : Bool) :
    slot r h a i 0 = a i := by
  cases i <;> simp [slot,noProbeYet,repair_eq r h 0 (by positivity)]

theorem slot_deriv (hr : 0 < r) (hh : 0 < h) (a : Bool → ℝ) (i : Bool) (t : ℝ) :
    HasDerivAt (slot r h a i) (speed r h a i t) t := by
  cases i
  · exact hasDerivAt_const t (a false)
  have he := (((hasDerivAt_id' t).const_mul (r+h)).neg.exp)
  have hw := (he.const_sub 1).const_mul (r/(r+h))
  convert (hw.mul_const (a false)).add (he.mul_const (a true)) using 1
  · ext u
    simp [slot,noProbeYet,repair_eq r h u (by positivity)]
  simp [speed,slot,noProbeYet,repair_eq r h t (by positivity)]
  field_simp
  ring

namespace Tank
variable (B : Tank)

def project (r k h d : ℝ) (a b : Bool → ℝ) (t : ℝ) : B.State → ℝ
  | none => 0
  | some (l,u,_) => exp (-d*t)*slot r h a l t*slot k h b u t

def tangent (r k h d : ℝ) (a b : Bool → ℝ) (t : ℝ) : B.State → ℝ
  | none => 0
  | some (l,u,_) =>
    (exp (-d*t)*(-d)*slot r h a l t + exp (-d*t)*speed r h a l t)*slot k h b u t
      + exp (-d*t)*slot r h a l t*speed k h b u t

theorem proj_deriv (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (d : ℝ)
    (a b : Bool → ℝ) (t : ℝ) :
    HasDerivAt (B.project r k h d a b) (B.tangent r k h d a b t) t := by
  apply hasDerivAt_pi.mpr
  rintro (_|⟨l,u,w⟩)
  · exact hasDerivAt_const t 0
  have hw : HasDerivAt (fun z => exp (-d*z)) (exp (-d*t)*(-d)) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-d)).exp)
  exact (hw.mul (slot_deriv hr hh a l t)).mul (slot_deriv hk hh b u t)

theorem generator_match (r k h d g : ℝ) (a b : Bool → ℝ) (t : ℝ) (j : B.State)
    (hj : j ∈ B.usable) :
    B.tangent r k h d a b t j = B.dynamics r k h d g (B.project r k h d a b t) j := by
  rcases j with _|⟨l,u,w⟩
  · simp [tangent,dynamics,row]
  obtain ⟨_,hl,hu⟩ := B.invariant l u w hj
  have h1 : (l ∧ B.a ≤ w.val) ↔ l := ⟨And.left,fun h => ⟨h,(hl h).1⟩⟩
  have h2 : (u ∧ B.b ≤ w.val) ↔ u := ⟨And.left,fun h => ⟨h,(hu h).1⟩⟩
  simp only [dynamics,ContinuousLinearMap.pi_apply,row,h1,h2]
  by_cases hw : w.val < B.W <;> cases l <;> cases u <;>
    simp [tangent,project,jump,speed,hw,slot] <;> ring

def outcome (a b : Bool → ℝ) (c : ℝ) : B.State → ℝ
  | none => c
  | some (l,u,_) => a l*b u + c

theorem stable (r k h d g c : ℝ) :
    B.dynamics r k h d g (fun _ => c) = 0 := by
  ext j
  rcases j with _|⟨l,u,w⟩
  · simp [dynamics,row]
  simp only [dynamics,ContinuousLinearMap.pi_apply,row]
  split_ifs <;> simp [jump]

theorem exact (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (d g t : ℝ) (a b : Bool → ℝ) (c : ℝ) :
    NormedSpace.exp ℝ (t • B.dynamics r k h d g) (B.outcome a b c) B.startState =
    exp (-d*t)*slot r h a true t*slot k h b true t + c := by
  refine solve (B.conserved r k h d g) B.init_mem
    (f:=fun s => B.project r k h d a b s + (fun _ : B.State => c))
    (u:=B.tangent r k h d a b) (v:=B.outcome a b c) ?_ ?_ ?_ t
  · intro s
    exact (B.proj_deriv hr hk hh d a b s).add_const _
  · intro s i hi
    rw [map_add,stable,add_zero]
    exact B.generator_match r k h d g a b s i hi
  · rintro (_|⟨l,u,w⟩) _
    · simp [outcome,project]
    simp [outcome,project,slot_zero hr hh,slot_zero hk hh]
end Tank
end RenewableSelfRevision.Latches
