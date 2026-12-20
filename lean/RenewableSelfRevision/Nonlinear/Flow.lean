import RenewableSelfRevision.Nonlinear.Contraction

/-! Existence, uniqueness and stability of the integral equation. The
a posteriori residual estimate also applies to approximate trajectories. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real Function
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {K : ℝ≥0}
  {b : (κ → ℝ) → (κ → ℝ)} (x : κ → ℝ) (w y : Path κ T)

def flow (b : (κ → ℝ) → (κ → ℝ)) (x : κ → ℝ) (w : Path κ T) : Path κ T :=
  if h : ∃ z, Solves b x w z then h.choose else 0

theorem solve (hb : LipschitzWith K b) : Solves b x w (flow b x w) := by
  have hc := contracting x w hb
  have he : ∃ z, Solves b x w z := by
    let z := ContractingWith.fixedPoint _ hc
    have hz : conjugate K b x w z = z := hc.fixedPoint_isFixedPt
    refine ⟨stretch z (rate K),?_⟩
    have h := congrArg (fun p => stretch p (rate K)) hz
    simp only [conjugate,stretch_cancel] at h
    exact h
  rw [flow,dif_pos he]
  exact he.choose_spec

theorem flow_eq (hb : LipschitzWith K b) :
    flow b x w = reflect x (center w + integ b (flow b x w)) := (solve x w hb).symm

theorem flow_at (hb : LipschitzWith K b) (t : Time T) :
    flow b x w t = reflectionAt x (center w + integ b (flow b x w)) t :=
  congrArg (fun p : Path κ T => p t) (flow_eq x w hb)

theorem flow_nonneg (hb : LipschitzWith K b) (t : Time T) :
    0 ≤ flow b x w t := by
  rw [flow_eq x w hb]
  exact reflect_nonneg x _ t

theorem flow_start (hb : LipschitzWith K b) (hT : 0 ≤ T) (hx : 0 ≤ x) :
    flow b x w ⟨0,le_rfl,hT⟩ = x := by
  let t : Time T := ⟨0,le_rfl,hT⟩
  let p := center w + integ b (flow b x w)
  have he : p t = 0 := by
    simp only [p,ContinuousMap.add_apply,center_apply,integ_apply _ _ hb.continuous,
      t,extend_mem w _ ⟨le_rfl,hT⟩,sub_self,intervalIntegral.integral_same,add_zero]
  rw [flow_eq x w hb]
  change reflect x p t = x
  ext j
  refine le_antisymm ((reflect_le x p t j _).mpr ⟨by simp [he],?_⟩) ?_
  · intro s hs
    have es : s = t := le_antisymm hs s.property.1
    rw [es,sub_self]
    exact hx j
  · have h := ((reflect_le x p t j _).mp le_rfl).1
    simpa [he] using h

theorem flow_residual (hb : LipschitzWith K b) :
    dist y (flow b x w) ≤ 2*exp (rate K*T)*dist y (picard b x w y) := by
  let c := rate K
  have hc : 0 < c := rate_pos _
  have he : IsFixedPt (conjugate K b x w) (stretch (flow b x w) (-c)) := by
    rw [IsFixedPt,conjugate,stretch_cancel]
    exact congrArg (fun p => stretch p (-c)) (solve x w hb)
  have hz := (contracting x w hb).dist_le_of_fixedPoint (stretch y (-c)) he
  rw [conjugate,stretch_cancel] at hz
  push_cast at hz
  rw [← show c = rate K from rfl,show (1:ℝ)-1/2 = 1/2 by norm_num] at hz
  have hd := shrink_dist y (picard b x w y) hc.le
  have hl := stretch_dist (stretch y (-c)) (stretch (flow b x w) (-c)) hc.le
  rw [stretch_cancel,stretch_cancel] at hl
  refine hl.trans ?_
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

theorem flow_unique (hb : LipschitzWith K b) (hy : Solves b x w y) : y = flow b x w := by
  have h := flow_residual x w y hb
  rw [show picard b x w y = y from hy,dist_self,mul_zero] at h
  exact dist_le_zero.mp h

theorem flow_dist (hb : LipschitzWith K b) (z : κ → ℝ) (v : Path κ T) :
    dist (flow b x w) (flow b z v) ≤ 2*exp (rate K*T)*(dist x z + 4*dist w v) := by
  refine (flow_residual z v _ hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact ((congrArg (fun r => dist r (picard b z v (flow b x w)))
    (show flow b x w = picard b x w (flow b x w) from (solve x w hb).symm))).trans_le
      (picard_dist b x w _ z v)

theorem flow_lipschitz (hb : LipschitzWith K b) :
    LipschitzWith ⟨10*exp (rate K*T),by positivity⟩
      (fun p : (κ → ℝ) × Path κ T => flow b p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => (flow_dist _ _ hb _ _).trans ?_
  rw [NNReal.coe_mk,Prod.dist_eq]
  have h := exp_pos (rate K*T)
  nlinarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem flow_continuous (hb : LipschitzWith K b) :
    Continuous (fun p : (κ → ℝ) × Path κ T => flow b p.1 p.2) :=
  (flow_lipschitz hb).continuous

end RenewableSelfRevision.Nonlinear
