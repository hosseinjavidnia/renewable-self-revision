import RenewableSelfRevision.Routed.Signals
import RenewableSelfRevision.Transport.Bridge
import RenewableSelfRevision.Joint.Law

/-! Lifting carried labels does not change the centering of a mark
determined by the unlabelled operation. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Finset
open scoped Classical InnerProductSpace
variable {S A V W : Type*} [Fintype S] [Fintype A] [Fintype V] {Q : Law S A}
    (R : Routes Q V) (o : S)

theorem lifted_mean (f : S → ℝ) :
    (R.lifted o).mean (R.start o) (fun z => f (R.mode o z)) = Q.mean o f := by
  let g := Q.solve o f
  let h := fun z => g (R.mode o z)
  have he : (R.lifted o).avg h = fun z => Q.avg g (R.mode o z) := by
    funext z
    apply sum_congr rfl
    intro a _
    change Q.p (R.mode o z) a * g (R.mode o ((R.lifted o).dest z a)) = _
    rcases (Q.nn (R.mode o z) a).eq_or_lt with hz|hp
    · simp [← hz]
    · rw [R.mode_succ o z a hp]
  have hid : h - (R.lifted o).avg h =
      (fun z => f (R.mode o z)) - (fun _ => Q.mean o f) := by
    rw [he]
    exact funext fun _ => Q.poisson o f _
  have hr := congrArg ((R.lifted o).mean (R.start o)) hid
  rw [map_sub,map_sub,invariant,mean_constant,sub_self] at hr
  exact sub_eq_zero.mp hr.symm

theorem lifted_center [NormedAddCommGroup W] [InnerProductSpace ℝ W] (J : S → A → W) :
    (R.lifted o).center (R.start o) ((R.lifted o).row (fun z => J (R.mode o z))) =
      Q.center o (Q.row J) := by
  apply ext_inner_left ℝ
  intro x
  rw [center_inner,center_inner]
  exact lifted_mean R o (fun i => ⟪x,Q.row J i⟫_ℝ)

theorem lift_admissible (z : R.Lift o) (w : List A) :
    (R.lifted o).admissible z w ↔ Q.admissible (R.mode o z) w := by
  rw [← weightPath_pos,← weightPath_pos,R.weight_lift o z w]

theorem reduce (h : R.Cut) {B : ℝ} (hb : R.Sufficient B) (hB : 0 ≤ B)
    (z : R.Lift o) (w : List A) (ha : (R.lifted o).admissible z w) :
    R.paid B (R.mode o z) (fun _ => B) w ↔
      Perron.paid (R.lifted o) (R.lists o) B z 0 w := by
  have he := (lift_admissible R o z w).mp ha
  rw [← R.read_full o B z]
  exact ⟨R.projection o B z (fun _ => B) w he (fun _ => ⟨hB,le_rfl⟩),
    R.funding o h hb z (fun _ => B) w he (R.ready_full hb _)⟩

end RenewableSelfRevision.Routed
