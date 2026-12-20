import RenewableSelfRevision.Sensitivity.Frontier
import RenewableSelfRevision.Sensitivity.Hessian
import RenewableSelfRevision.Sensitivity.Common
import RenewableSelfRevision.Routed.Marked
import RenewableSelfRevision.Routed.Regimes

/-! Actual marks of funded paths, including words with zero reference mass.
The time limit ignores n = 0, where our multiplied window always holds. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S A V m : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V] [Fintype m]
    (M : Block S A)

section Vector
variable (J : S → A → Routed.Vec m) (t : Routed.Vec m →L[ℝ] ℝ)
  (R : Routes (Routed.law M J t) V) (o : S)

theorem routed_gradient :
    HasFDerivAt (Joint.logPrice M J)
      (ContinuousLinearMap.apply ℝ ℝ (Routed.current M J t o)) t :=
  Joint.price_derivative M J t o

theorem labelled_gradient :
    HasFDerivAt (Joint.logPrice M J)
      (ContinuousLinearMap.apply ℝ ℝ ((R.lifted o).center (R.start o)
        ((R.lifted o).row (fun z => J (R.mode o z))))) t := by
  rw [Routed.lifted_center]
  exact routed_gradient M J t o

theorem labelled_curvature (u v : Routed.Vec m →L[ℝ] ℝ) :
    (fderiv ℝ (fderiv ℝ (Joint.logPrice M J)) t) u v =
      covariance (pull (R.mode o) (Joint.markPrice J u))
        (pull (R.mode o) (Joint.markPrice J v)) (R.start o) (R.lifted o) := by
  let L := ofLaw (R.lifted o)
  let U := pull (R.mode o) (Joint.markPrice J u)
  let W := pull (R.mode o) (Joint.markPrice J v)
  have he (s : ℝ) :
      (Joint.biased M J (t+s • u)).localMean (Joint.markPrice J v) o =
        (L.tilt U s).localMean W (R.start o) := by
    rw [shift_price]
    let P := (Joint.biased M J t).tilt (Joint.markPrice J u) s
    let Q := (L.tilt U s).eigen.law
    have H : Projects P Q (R.mode o) :=
      pull_projection _ _ _ _ (routed_projection _ R o) s
    let f := P.eigen.law.row (Joint.markPrice J v)
    let g := P.eigen.law.solve o f
    let h := fun z => g (R.mode o z)
    have h1 : Q.row W = fun z => f (R.mode o z) := by
      funext i
      simp only [W,f,row,pull,H.rows]
    have h2 : Q.avg h = fun z => P.eigen.law.avg g (R.mode o z) := by
      funext z
      apply sum_congr rfl
      intro a _
      rcases (Q.nn z a).eq_or_lt with hz|hp
      · rw [← H.rows,← hz,zero_mul,zero_mul]
      · rw [H.rows]
        simp only [h,H.next z a hp]
        rfl
    have hid : h - Q.avg h = Q.row W - (fun _ => P.eigen.law.mean o f) := by
      rw [h1,h2]
      exact funext fun _ => P.eigen.law.poisson o f _
    have hr := congrArg (Q.mean (R.start o)) hid
    rw [map_sub,map_sub,invariant,mean_constant,sub_self] at hr
    exact (sub_eq_zero.mp hr.symm).symm
  rw [hessian M J t u v o]
  have h := directional_mean M J t u o (Joint.markPrice J v)
  simp_rw [he] at h
  exact h.unique (response_derivative_zero L U W (R.start o) |>.congr_deriv
    (by rw [show L = ofLaw _ from rfl,law_ofLaw]))

end Vector

variable (J : S → A → ℝ) (o : S) (t : ℝ)

omit [Fintype V] in
theorem low_current (R : Routes M.eigen.law V) {r : ℝ} (hr : r < M.localMean J o) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (B : ℝ) (n : ℕ),
      M.mass o (fun w => R.paid B o (fun _ => B) w ∧ total M J o w ≤ r*n) n ≤
      C * M.eigen.root^n * exp (-c*n) := by
  obtain ⟨C,c,hC,hc,h⟩ := M.rare_low_current J o hr
  have hu (n : ℕ) (F : List A → Prop) (hF : ∀ w, F w → total M J o w ≤ r*n) :
      M.mass o F n ≤ C * M.eigen.root^n * exp (-c*n) :=
    h o n _ (fun _ hw => (mem_histories ..).mp (mem_filter.mp hw).1)
      (fun w hw _ => hF w (mem_filter.mp hw).2)
  exact ⟨C,c,hC,hc,fun _ n => hu n _ (fun _ hw => hw.2)⟩

theorem rate_eq : rate M J o t = current M J t := (current_eq M J o t).symm

variable (R : Routes (M.tilt J t).eigen.law V)

theorem actual_sum (z : R.Lift o) (w : List A) (hw : (R.lifted o).admissible z w) :
    (R.lifted o).accumulated (pull (R.mode o) J) z w = total M J (R.mode o z) w := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [accumulated,ih _ hw.2,R.mode_succ o z a hw.1]
    rfl

theorem actual_mass (H : List A → ℝ → Prop) (B : ℝ) (n : ℕ) :
    Upper.mass (Joint.physical M (R.mode o)) (R.start o)
      (fun w => R.paid B o (fun _ => B) w ∧ H w
         ((R.lifted o).accumulated (pull (R.mode o) J) (R.start o) w)) n =
    M.mass o (fun w => R.paid B o (fun _ => B) w ∧ H w (total M J o w)) n := by
  rw [Upper.mass,mass,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have hi : R.mode o (R.start o) = o := rfl
  by_cases hw : (R.lifted o).admissible (R.start o) w
  · simp only [actual_sum M J o t R _ _ hw,Joint.physical,hi]; congr 1
  · have hh := le_antisymm (le_of_not_gt (mt ((R.lifted o).weightPath_pos ..).mp hw))
      ((R.lifted o).weightPath_nn (R.start o) w)
    have hz : (M.tilt J t).weight o w = 0 := by
      rw [(M.tilt J t).eigen.telescoping,R.weight_start,hh,mul_zero]
    rw [tilt_weight] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right (exp_pos _).ne'
    simp [Joint.physical,hi,h0]

end RenewableSelfRevision.Sensitivity
