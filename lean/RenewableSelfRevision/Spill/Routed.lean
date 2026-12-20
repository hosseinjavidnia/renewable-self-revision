import RenewableSelfRevision.Spill.Common
import RenewableSelfRevision.Routed.Law
noncomputable section
namespace RenewableSelfRevision.Spill.Physical
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve Routed
open scoped Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))
    {γ : ℝ} {e : ℝ → ℝ}
    (hcut : R.Cut) (hmean : ∀ l, Routed.load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e)

def deviation (B : ℝ) (i : R.Lift o) (w : List A) :=
  (B/w.length) • ((law M J t).accumulated J (R.mode o i) w - w.length • current M J t o)

theorem measured (x : Vec m) (δ : ℝ) :
    rare (R.lifted o) (service R o check test)
      (fun B i w => δ ≤ ‖deviation M J t R o B i w + x‖) ↔
    rare (R.lifted o) (service R o check test)
      (fun B i w => δ ≤ ‖centeredMark (R.lifted o) (obs M J t R o)
        (signal (CriticalLine R o) m) B i w + x‖) := by
  constructor <;> intro hh <;> apply smaller _ _ hh <;>
    filter_upwards with B <;> filter_upwards with n i w _ ha _ <;>
    rw [centeredMark,actual_mark M J t R o i w ha,deviation] <;> exact id

def reference := cost (R.lifted o) (R.start o) (obs M J t R o)
  (0:JointVec (CriticalLine R o) m →L[ℝ] ℝ) (resource m) D

include hcut hmean hg ht in
theorem test_cost :
    coefficient M J t R o D = reference M J t R o D ↔
      ∀ δ : ℝ, 0 < δ → rare (R.lifted o) (service R o check test)
        (fun B i w => δ ≤ ‖deviation M J t R o B i w‖) := by
  have hh := operational (R.lifted o) (R.start o) (obs M J t R o) (service R o check test)
    (surplus R o) (critical R o) (resource m) (obs_center M J t R o)
    (surplus_mean R o) (fun _ _ _ => rfl) hg (bracket R o check test D hcut hmean ht)
    (signal (CriticalLine R o) m)
  apply hh.trans
  refine forall_congr' fun δ => forall_congr' fun _ => ?_
  simpa only [add_zero] using (measured M J t R o check test 0 δ).symm

include hcut hmean hg ht in
theorem reference_bounds :
    Upper.Bounds (R.lifted o).weightPath (fun B _ => service R o check test B) 0
      (-reference M J t R o D) :=
  baseline (R.lifted o) (R.start o) (obs M J t R o) (service R o check test)
    (surplus R o) (critical R o) (resource m) (obs_center M J t R o)
    (surplus_mean R o) (fun _ _ _ => rfl) hg (bracket R o check test D hcut hmean ht)

end RenewableSelfRevision.Spill.Physical
