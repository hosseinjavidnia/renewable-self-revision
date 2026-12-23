import RenewableSelfRevision.Paired.Sampling
import RenewableSelfRevision.Paired.SixPaths
import RenewableSelfRevision.Triangle.Words

/-! Specialization of the backward sampler to the two stock processes.
A sequence consisting entirely of deposits survives for any horizon, so
the conditioning mass is positive even when both stores start full. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle
open scoped Classical

scoped instance fourAlphabet : Fintype Act := ⟨alphabet, mem_letters⟩
scoped instance sixAlphabet : Fintype JointOffer :=
  ⟨{.takeL, .takeR, .takeBoth, .addL, .addR, .addBoth}, by intro a; cases a <;> decide⟩

theorem offer_counts : Fintype.card Act = 4 ∧ Fintype.card JointOffer = 6 := by decide

private theorem fourSurvival (b : ℕ) (s : State) (w : List Act) :
    Sampling.survives step (Valid b) s w ↔ survives b s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [Sampling.survives, survives, ih]

private theorem sixSurvival (b : ℕ) (s : State) (w : List JointOffer) :
    Sampling.survives jointStep (Valid b) s w ↔ jointSurvives b s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [Sampling.survives, jointSurvives, ih]

theorem four_live (b n : ℕ) :
    Sampling.live step (Valid b) full n = Triangle.live b full n := by
  ext w
  rw [Sampling.mem_live, live_mem, fourSurvival]

theorem four_conditional (b : ℕ) (w : List Act) :
    Sampling.path step (Valid b) full w =
      if survives b full w then 1 / ((Triangle.live b full w.length).card : ℝ) else 0 := by
  letI : Nonempty Act := ⟨.addL⟩
  rw [Sampling.conditional_path, fourSurvival, four_live]

theorem six_conditional (b : ℕ) (w : List JointOffer) :
    Sampling.path jointStep (Valid b) full w =
      if jointSurvives b full w then
        1 / ((Sampling.live jointStep (Valid b) full w.length).card : ℝ) else 0 := by
  letI : Nonempty JointOffer := ⟨.addL⟩
  rw [Sampling.conditional_path, sixSurvival]

theorem sampling_mass (b n : ℕ) :
    (∑ w ∈ Triangle.live b full n, Sampling.path step (Valid b) full w) = 1 ∧
    (∑ w ∈ Sampling.live jointStep (Valid b) full n,
      Sampling.path jointStep (Valid b) full w) = 1 := by
  letI : Nonempty Act := ⟨.addL⟩
  letI : Nonempty JointOffer := ⟨.addL⟩
  have ready : Valid b full := Nat.zero_le _
  rw [← four_live]
  constructor
  · apply Sampling.normalized
    refine ⟨List.replicate n Act.addL, (Sampling.mem_live ..).mpr ⟨List.length_replicate .., ?_⟩⟩
    induction n with
    | zero => exact ready
    | succ n ih => rw [List.replicate_succ, Sampling.survives]; exact ⟨ready, ih⟩
  · apply Sampling.normalized
    refine ⟨List.replicate n JointOffer.addL, (Sampling.mem_live ..).mpr ⟨List.length_replicate .., ?_⟩⟩
    induction n with
    | zero => exact ready
    | succ n ih => rw [List.replicate_succ, Sampling.survives]; exact ⟨ready, ih⟩

end RenewableSelfRevision.Paired
