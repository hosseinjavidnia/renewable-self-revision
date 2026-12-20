import RenewableSelfRevision.Commissioning.Fit

noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Formation RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

abbrev Action := Bool × Bool
def correct (i : Plant) (b : Bool) : Action :=
  match i with
  | .catalyst => (b,b)
  | .exchange => (b,false)

def trial (i : Plant) (a : Action) := Desk.executable i a.2
def costFloor : Plant → ℝ
  | .catalyst => 0.85
  | .exchange => 0.1

def permit (i : Plant) (s b : Bool) (r : ℚ) (y : Readings) : Prop :=
  (∀ a, trial i a → a ≠ correct i b →
    y (endAt s (b,.inl a))+r < y (endAt s (b,.inl (correct i b)))-r) ∧
  ∀ j, 0 < y (endAt s (b,.inr j))-r

structure Terminals (R : Bool → Bool → d.Ω → Outcome.Path n) (F : Index → ℝ) where
  E : Bool → Bool → Action → Bool → Set d.Ω
  law : ∀ s b a, trial i a → F (endAt s (b,.inl a)) = d.score s (R s) b (E s b a)
  winner : ∀ s b, d.goal s (R s) b ⊆ E s b (correct i b) b
  other : ∀ s b a, trial i a → a ≠ correct i b →
    d.Allowed s (R s) b a.1 a.2 (E s b a)
  margin : ∀ s b j,
    (1+costFloor i)*F (endAt s (b,.inl (correct i b)))-1 ≤ F (endAt s (b,.inr j))

theorem correct_feasible (i : Plant) (b : Bool) : trial i (correct i b) := by
  cases i <;>simp [trial,Desk.executable,correct]

theorem excluded {b : Bool} {a : Action} (ht : trial i a) (ha : a ≠ correct i b) :
    ¬ Desk.agrees i b a.1 a.2 := by
  rintro ⟨hl,hh⟩
  apply ha
  cases i
  · exact Prod.ext hl (hh rfl)
  exact Prod.ext hl (ht rfl)

variable {d} {R : Bool → Bool → d.Ω → Outcome.Path n} {F : Index → ℝ}
    (T : Terminals d R F) {r : ℚ} {y : Readings}

include T in
theorem refusal (s : Bool) :
    F (endAt s (true,.inl (false,false))) < 0.75 := by
  have ht : trial i (false,false) := fun _ => rfl
  have hx : (false,false) ≠ correct i true := by cases i <;>simp [correct]
  rw [T.law s true _ ht]
  have hw := d.wrong_write true s (R s) _ (T.other s true _ ht hx) Bool.false_ne_true
  cases i <;>norm_num [Hardware.Decision.maxOther] at hw <;>linarith

include T in
theorem urgency (s : Bool) (h : ∀ j, |(y j:ℝ)-F j| ≤ r) :
    (risk s r y:ℝ) ∈ Icc (0.25:ℝ) 1 := by
  obtain ⟨_,hu⟩ := abs_le.mp (h (endAt s (true,.inl (false,false))))
  have he := refusal T s
  simp only [risk,Rat.cast_sub,Rat.cast_one,Rat.cast_max,Rat.cast_zero]
  constructor
  · exact le_sub_comm.mpr (max_le (by norm_num) (by linarith))
  exact sub_le_self _ (le_max_left ..)

include T in
theorem endpoints (s b : Bool) (hs : d.Socket) (hr : (r:ℝ) ≤ 0.00001)
    (h : ∀ j, |(y j:ℝ)-F j| ≤ r) : permit i s b r y := by
  have hf := T.law s b _ (correct_feasible i b)
  have hl := d.guard b s (R s) _ (T.winner s b)
  have hw := abs_le.mp (h (endAt s (b,.inl (correct i b))))
  constructor
  · intro a ht ha
    have hc := (d.command b s (R s) hs _ _ (T.winner s b) (excluded ht ha)
      (T.other s b a ht ha)).2
    have he := abs_le.mp (h (endAt s (b,.inl a)))
    rw [←Rat.cast_lt (K:=ℝ)]
    push_cast
    linarith [T.law s b a ht]
  intro j
  have hv := T.margin s b j
  have he := abs_le.mp (h (endAt s (b,.inr j)))
  rw [←Rat.cast_lt (K:=ℝ)]
  push_cast
  cases i <;>norm_num [costFloor] at hv hl <;>linarith

end RenewableSelfRevision.Commissioning
