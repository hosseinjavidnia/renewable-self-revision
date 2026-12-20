import RenewableSelfRevision.Hardware.Price
import RenewableSelfRevision.Predictor.Cue
import RenewableSelfRevision.Predictor.Commit
import RenewableSelfRevision.Predictor.Acquisition

open Real Set MeasureTheory ProbabilityTheory Filter Topology RenewableSelfRevision.Predictor
noncomputable section
namespace RenewableSelfRevision.Hardware.Records

/- Each paid instruction receives an observation and a fresh random
tape symbol. The output includes all resource marks and expenditures.
Inputs can be chosen by the physical state from the previous transcript. -/
variable {S H I O : Type*}

def trace (step : S → I → S × O) (drive : List O → I) : ℕ → S → List O → S × List O
  | 0, s, r => (s,r)
  | n+1, s, r =>
    let (t,o) := step s (drive r)
    trace step drive n t (o :: r)

theorem identical (step : H → I → H × O) (bus : S → I → S × O) (code : H → S)
    (h : ∀ s i, Prod.map code id (step s i) = bus (code s) i)
    (drive : List O → I) (n : ℕ) (s : H) (r : List O) :
    Prod.map code id (trace step drive n s r) = trace bus drive n (code s) r := by
  induction n generalizing s r with
  | zero => rfl
  | succ n ih =>
    rw [trace,trace,←h]
    exact ih _ _

/-- The factor-through-record condition includes private state,
elapsed time and any counters visible across the boundary. -/
def limited (step : H → I → H × O) (code : H → S) :=
  ∀ s t, code s = code t → ∀ i, Prod.map code id (step s i) = Prod.map code id (step t i)

theorem compile [Nonempty O] (step : H → I → H × O) (code : H → S) :
    limited step code ↔ ∃ bus : S → I → S × O,
      ∀ s i, Prod.map code id (step s i) = bus (code s) i := by
  classical
  constructor
  · intro h
    let bus (x : S) (i : I) := if hx : ∃ t, code t = x then
      Prod.map code id (step hx.choose i) else (x, Classical.arbitrary O)
    refine ⟨bus,fun s i => ?_⟩
    rw [show bus (code s) i = _ from dif_pos (show ∃ t, code t = code s from ⟨s,rfl⟩)]
    exact h _ _ (Exists.choose_spec (show ∃ t, code t = code s from ⟨s,rfl⟩)).symm i
  rintro ⟨bus,h⟩ s t he i
  rw [h,h,he]

theorem bits (b : ℕ) : Fintype.card (Fin b → Bool) = 2^b := by simp

theorem attained [Nonempty O] (b : ℕ) (n : ℕ) (r : List O) (drive : List O → I)
    (u : List O → ℝ) :
    {z | ∃ step : H → I → H × O, ∃ code : H → Fin b → Bool,
      limited step code ∧ ∃ x, z = u (trace step drive n x r).2} ⊆
    {z | ∃ bus : (Fin b → Bool) → I → (Fin b → Bool) × O, ∃ x,
      z = u (trace bus drive n x r).2} := by
  rintro _ ⟨step,code,h,x,rfl⟩
  obtain ⟨bus,hb⟩ := (compile step code).mp h
  exact ⟨bus,code x, congrArg (fun y => u y.2) (identical _ _ _ hb drive n x r)⟩

theorem realizes (b : ℕ) (bus : (Fin b → Bool) → I → (Fin b → Bool) × O) :
    limited bus id := by intro x y he; rw [show x = y from he];simp

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}

/-- Binary permutation intervention. 'guess' guesses the unknown
permutation from the fresh wire and retained information. -/
theorem one_bit (T : Training μ F) (guess perm : Ω → Bool)
    (h : 1/2 < μ.real T.A - mistake T.n (T.q-T.p)) (he : Measurable perm)
    (ha : Measurable guess) (hf : ∀ i, μ.real (perm ⁻¹' {i}) = 1/2)
    (hi : IndepFun guess perm μ) :
    μ.real {ω | guess ω = perm ω} < μ.real (T.A ∩ T.right) :=
  (equiprobable he ha hf hi).trans_lt ((h.trans_le (le_max_right _ _)).trans_le T.acquired)

end RenewableSelfRevision.Hardware.Records
