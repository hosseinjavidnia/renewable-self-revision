import RenewableSelfRevision.Paired.Readiness
import RenewableSelfRevision.Spill.Counter

/-! Each offered transfer contributes its own excess to the counter.
A joint deposit can therefore count at both stores on the same step. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle Markov Spill

private def coord {α : Type} (j : Bool) (x : α × α) : α := if j then x.1 else x.2

private def deficit (j : Bool) (x : ℕ × ℕ) : ℝ := (coord j x : ℕ)

private theorem deposit (i : ℕ) :
    max 0 ((i : ℝ) + -1) = ((i - 1 : ℕ) : ℝ) ∧
    max 0 (1 + -(i : ℝ)) = if i = 0 then 1 else 0 := by
  cases i <;> simp

private theorem four_transfer (s : State) (a : Act) (j : Bool) :
    let x := deficit j s + coord j (fourDebit a)
    max 0 x = deficit j (step s a) ∧ max 0 (-x) = deficit j (fourSpill s a) := by
  cases a <;> cases j <;>
    simp [deficit, coord, fourDebit, step, fourSpill, Triangle.spill, (deposit _).1, (deposit _).2] <;>
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.1, Nat.cast_nonneg (α := ℝ) s.2]

private theorem six_transfer (s : State) (a : JointOffer) (j : Bool) :
    let x := deficit j s + coord j (jointDebit a)
    max 0 x = deficit j (jointStep s a) ∧ max 0 (-x) = coord j (jointSpill s a) := by
  cases a <;> cases j <;>
    simp [deficit, coord, jointDebit, jointStep, jointSpill, (deposit _).1, (deposit _).2] <;>
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.1, Nat.cast_nonneg (α := ℝ) s.2]

private theorem four_excess (s : State) (j : Bool) (w : List (Act × Bool)) :
    excess (deficit j s) (fourLaw.book ((design .A).posting j) () w) =
      deficit j (fourRejected s (w.map Prod.fst)) := by
  induction w generalizing s with
  | nil => simp [Law.book, excess, fourRejected, deficit, coord]
  | cons a w ih =>
    have hp : (design .A).posting j () a = [coord j (fourDebit a.1)] := by cases j <;> rfl
    rw [Law.book, hp, List.singleton_append, excess, (four_transfer s a.1 j).1,
      (four_transfer s a.1 j).2, List.map_cons, fourRejected]
    change _ + excess _ (fourLaw.book _ () w) = _
    rw [ih]
    cases j <;> simp [deficit, coord]

private theorem six_excess (s : State) (j : Bool) (w : List JointOffer) :
    excess (deficit j s) (sixLaw.book ((design .D).posting j) () w) =
      coord j (jointSpills s w) := by
  induction w generalizing s with
  | nil => simp [Law.book, excess, jointSpills, coord]
  | cons a w ih =>
    have hp : (design .D).posting j () a = [coord j (jointDebit a)] := by cases j <;> rfl
    rw [Law.book, hp, List.singleton_append, excess, (six_transfer s a j).1,
      (six_transfer s a j).2, jointSpills]
    change _ + excess _ (sixLaw.book _ () w) = _
    rw [ih]
    cases j <;> simp [coord]

/-- The order of the two measured counters is left, then right. -/
def Design.rejections (d : Design) (w : List d.Letter) : ℝ × ℝ :=
  (counter d.law d.posting true () w, counter d.law d.posting false () w)

theorem rejected_ABC (w : List (Act × Bool)) :
    let u := fourRejected full (w.map Prod.fst)
    let pair := ((u.1 : ℝ), (u.2 : ℝ))
    (design .A).rejections w = pair ∧ (design .B).rejections w = pair ∧
      (design .C).rejections w = pair := by
  intro u pair
  have h : (design .A).rejections w = pair := by
    have hl := four_excess full true w
    have hr := four_excess full false w
    simp [full, deficit, coord] at hl hr
    exact Prod.ext hl hr
  exact ⟨h,h,h⟩

theorem rejected_DE (w : List JointOffer) :
    (design .D).rejections w = jointSpills full w ∧
      (design .E).rejections w = jointSpills full w := by
  have h : (design .D).rejections w = jointSpills full w := by
    have hl := six_excess full true w
    have hr := six_excess full false w
    simp [full, deficit, coord] at hl hr
    exact Prod.ext hl hr
  exact ⟨h,h⟩

/-- The measured spill statistic uses the same scale as the limiting theorem. -/
theorem Design.scaled_project (d : Design) (v : ℝ × ℝ) (B : ℝ) (w : List d.Letter) :
    project v (Spill.scaled d.law d.posting true B () w,
      Spill.scaled d.law d.posting false B () w) = B / w.length * project v (d.rejections w) := by
  simp only [project, Spill.scaled, Design.rejections]
  ring

end RenewableSelfRevision.Paired
