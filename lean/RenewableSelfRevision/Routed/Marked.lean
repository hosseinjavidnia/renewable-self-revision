import RenewableSelfRevision.Routed.Readiness

/-! Full routed histories at a finite price, from the original mode. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve
open scoped Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)

abbrev law := (biased M J t).eigen.law

variable (R : Routes (law M J t) V) (o : S)

def current := (law M J t).center o ((law M J t).row J)

abbrev obs := sample (critical R o) (fun z => J (R.mode o z)) (current M J t o)

theorem obs_lift :
    Joint.lift (R.lifted o) (obs M J t R o) (signal (CriticalLine R o) m)
      M (R.mode o) J t (current M J t o) :=
  ⟨fun _ _ => rfl,fun _ _ h => R.mode_succ o _ _ h,fun _ _ _ => rfl⟩

theorem obs_center :
    (R.lifted o).center (R.start o) ((R.lifted o).row (obs M J t R o)) = 0 :=
  sample_center (R.lifted o) (R.start o) (critical R o) _ (current M J t o)
    (lifted_center R o J) (critical_center R o)

variable (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))

def event (B ε : ℝ) (i : R.Lift o) (w : List A) :=
  service R o check test B i w ∧
  currentSize ((law M J t).accumulated J (R.mode o i) w -
    w.length • current M J t o) ≤ w.length*ε

theorem actual_mark (i : R.Lift o) (w : List A) (hw : (R.lifted o).admissible i w) :
    signal (CriticalLine R o) m ((R.lifted o).accumulated (obs M J t R o) i w) =
    (law M J t).accumulated J (R.mode o i) w - w.length • current M J t o := by
  induction w generalizing i with
  | nil => simp [accumulated]
  | cons a w ih =>
    rw [accumulated,map_add,obs,sample_mark,ih _ hw.2,R.mode_succ o i a hw.1,
      accumulated,List.length_cons,add_smul,one_smul]
    abel

theorem mass_equality (i : R.Lift o) (B ε : ℝ) (n : ℕ) :
    Upper.mass (physical M (R.mode o)) i (event M J t R o check test B ε i) n =
    Upper.mass (physical M (R.mode o)) i
      (counted (R.lifted o) (obs M J t R o) (signal (CriticalLine R o) m)
        (service R o check test) currentSize B ε i) n := by
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : (R.lifted o).admissible i w
  · simp only [event,counted,actual_mark M J t R o i w hw]; congr 1
  · have hh := le_antisymm (le_of_not_gt (mt ((R.lifted o).weightPath_pos ..).mp hw))
      ((R.lifted o).weightPath_nn i w)
    simp [path_weight _ _ _ M _ _ _ _ (obs_lift M J t R o),hh]

def coefficient := cost (R.lifted o) (R.start o) (obs M J t R o)
  (signal (CriticalLine R o) m) (resource m) D

end RenewableSelfRevision.Routed
