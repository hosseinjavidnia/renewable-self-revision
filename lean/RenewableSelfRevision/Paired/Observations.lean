import RenewableSelfRevision.Paired.Readiness
import RenewableSelfRevision.Paired.Drift
import RenewableSelfRevision.Paired.Noise

/-! Each transaction posts one signed net debit per store. There are no
other reserve channels in this experiment. Acceptance depends on stocks
at offer boundaries, independently of revision counts. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Markov Markov.Law Filter Topology

def Design.other (d : Design) : Empty → Unit → d.Letter → List ℝ := Empty.elim

theorem Design.no_other (d : Design) :
    ∀ j, d.law.center () (d.law.row (net (d.other j))) < 0 := fun j => j.elim

theorem Design.debit_net (d : Design) :
    ∀ j i a, net (d.posting j) i a = store j (d.signal i a) := by
  intro j i a
  cases i
  simp [net, Design.posting]

/-- At every capacity the outer and inner readiness tests permit zero error. -/
theorem Design.readiness (d : Design) :
    Joint.Readiness d.law d.ready d.other d.posting triangle (fun _ => 0) := by
  refine ⟨tendsto_const_nhds, Eventually.of_forall (fun _ => le_rfl), ?_, ?_⟩
  · filter_upwards with B i w _ h
    exact ⟨0, le_rfl, by simpa only [add_zero, one_mul] using h⟩
  · filter_upwards with B i w _ _ _ h
    simpa only [sub_zero, one_mul] using h.1

def Design.count (d : Design) (w : List d.Letter) : ℝ := (w.map d.revision).sum

theorem Design.count_centered (d : Design) (i : Unit) (w : List d.Letter) :
    Paired.revision (d.law.accumulated d.signal i w) = d.count w - w.length / 2 := by
  induction w generalizing i with
  | nil => simp [accumulated, Design.count]
  | cons a w ih =>
    rw [accumulated, map_add, ih]
    have h : Paired.revision (d.signal i a) = d.revision a - 1/2 := rfl
    simp only [h, Design.count, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

theorem counts_AB (w : List (Triangle.Act × Bool)) :
    (design .A).count w = fourCount false (w.map Prod.fst) ∧
    (design .B).count w = fourCount true (w.map Prod.fst) := by
  simp [Design.count, design, fourCount, List.map_map, Function.comp_def]

theorem count_C (w : List (Triangle.Act × Bool)) :
    (design .C).count w = noisyCount (w.map Prod.fst) (w.map Prod.snd) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [Design.count, noisyCount, List.map_cons, List.zipWith_cons_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    rfl

theorem counts_DE (w : List JointOffer) :
    (design .D).count w = jointCount false w ∧
    (design .E).count w = jointCount true w := ⟨rfl,rfl⟩

end RenewableSelfRevision.Paired
