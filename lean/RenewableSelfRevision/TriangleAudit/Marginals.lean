import RenewableSelfRevision.Triangle.Physical

/-!
# What equality of the mark marginals means

Before the survival filter a permutation of letters preserves uniform
word mass and the entire stream of change indicators. After the filter
even the two-step histograms may differ.
-/

namespace RenewableSelfRevision.TriangleAudit
open Triangle Triangle.Act Finset

def flipR : Act → Act
  | takeL => takeL
  | addL => addL
  | takeR => addR
  | addR => takeR

theorem flip_twice (a : Act) : flipR (flipR a) = a := by cases a <;> rfl

theorem flip_word (w : List Act) : (w.map flipR).map flipR = w := by
  simp [List.map_map,Function.comp_def,flip_twice]

theorem flip_changes (d : Bool) (w : List Act) :
    (w.map flipR).map (change d) = w.map (change (!d)) := by
  rw [List.map_map]
  have he : change d ∘ flipR = change (!d) := by
    funext a
    cases a <;> cases d <;> decide
  rw [he]

theorem raw_marginals (n : ℕ) (f : List ℕ → Prop) [DecidablePred f] :
    ((words n).filter (fun w => f (w.map (change false)))).card =
    ((words n).filter (fun w => f (w.map (change true)))).card := by
  apply card_bij (fun w _ => w.map flipR)
  · intro w hw
    simpa only [mem_filter,word_mem,List.length_map,flip_changes] using hw
  · intro w _ u _ h
    simpa only [flip_word] using congrArg (List.map flipR) h
  · intro w hw
    refine ⟨w.map flipR,?_,flip_word w⟩
    simpa only [mem_filter,word_mem,List.length_map,flip_changes] using hw

def legal (b : ℕ) (s : State) : List Act → Bool
  | [] => decide (Valid b s)
  | a::w => decide (Valid b s) && legal b (step s a) w

theorem legal_iff (b : ℕ) (s : State) (w : List Act) :
    legal b s w = true ↔ survives b s w := by
  induction w generalizing s with
  | nil => simp [legal,survives]
  | cons a w ih => simp [legal,survives,ih]

theorem experiment_eq (b n : ℕ) :
    experiment b n = (words n).filter (fun w => legal b full w = true) := by
  rw [physical_live]
  ext w
  simp [legal_iff]

noncomputable def hist (d : Bool) (k : ℕ) :=
  ((experiment 1 2).filter (fun w => changes d w = k)).card

theorem histogram :
    (experiment 1 2).card = 12 ∧
    hist false 0 = 4 ∧ hist false 1 = 8 ∧ hist false 2 = 0 ∧
    hist true 0 = 3 ∧ hist true 1 = 6 ∧ hist true 2 = 3 := by
  unfold hist
  rw [experiment_eq]
  decide

end RenewableSelfRevision.TriangleAudit
