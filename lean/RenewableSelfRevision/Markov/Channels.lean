import RenewableSelfRevision.Markov.Clock

/-! Simultaneous tests in carried coordinates. The outer comparison
tests only transaction boundaries. The inner comparison even allows the
lists on an edge to be interleaved arbitrarily. Each store keeps its order. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient
variable {S A κ : Type*} [Fintype A] (Q : Law S A) (L : κ → S → A → List ℝ)

def balances (x : κ → ℝ) (i : S) (w : List A) (j : κ) :=
  run (x j) (Q.book (L j) i w)

theorem balances_nil (x : κ → ℝ) (i : S) : Q.balances L x i [] = x := rfl

theorem balances_join (x : κ → ℝ) (i : S) (u v : List A) :
    Q.balances L x i (u++v) = Q.balances L (Q.balances L x i u) (Q.last i u) v := by
  funext j
  simp only [balances,book_append,joined]

theorem balances_nn {x : κ → ℝ} (hx : 0 ≤ x) (i : S) (w : List A) :
    0 ≤ Q.balances L x i w := fun j => end_nonneg (hx j) _

/-- All edge endpoints including time zero satisfy the given test. -/
def endpoints (P : (κ → ℝ) → Prop) (x : κ → ℝ) (i : S) (w : List A) :=
  ∀ a b, w = a ++ b → P (Q.balances L x i a)

def inside (x : κ → ℝ) (i : S) (a : A) (k : κ → ℕ) (j : κ) :=
  run (x j) ((L j i a).take (k j))

def everyStep (P : (κ → ℝ) → Prop) (x : κ → ℝ) (i : S) (w : List A) : Prop :=
  Q.endpoints L P x i w ∧ ∀ u a v, w = u ++ a::v →
    ∀ k, P (inside L (Q.balances L x i u) (Q.last i u) a k)

theorem everyStep_join {P : (κ → ℝ) → Prop} {x : κ → ℝ} {i : S} {w v : List A}
    (hw : Q.everyStep L P x i w)
    (hv : Q.everyStep L P (Q.balances L x i w) (Q.last i w) v) :
    Q.everyStep L P x i (w++v) := by
  constructor
  · intro a b e
    rcases List.append_eq_append_iff.mp e with ⟨r,h,h'⟩|⟨r,h,h'⟩
    · rw [h,balances_join]
      exact hv.1 _ _ h'
    · exact hw.1 _ _ h
  · intro u a b e k
    rcases List.append_eq_append_iff.mp e with ⟨r,h,h'⟩|⟨r,h,h'⟩
    · rw [h,balances_join,last_append]
      exact hv.2 r a b h' k
    · cases r with
      | nil =>
        rw [List.append_nil] at h
        rw [h] at hv
        exact hv.2 [] a b h'.symm k
      | cons c r =>
        rw [List.cons_append,List.cons.injEq] at h'
        rw [← h'.1] at h
        exact hw.2 u a r h k

theorem everyStep_funded {P : (κ → ℝ) → Prop} {x : κ → ℝ} {i : S} {w : List A}
    {B : ℝ} (hp : ∀ y, P y → ∀ j, y j ≤ B) (hx : 0 ≤ x)
    (hw : Q.everyStep L P x i w) (j : κ) :
    funded B (B-x j) (Q.book (L j) i w) := by
  induction w generalizing i x with
  | nil =>
    rw [funded_iff (hx j)]
    intro u v e
    change [] = u++v at e
    rw [(List.nil_eq_append_iff.mp e).1]
    exact hp _ (hw.1 [] [] rfl) j
  | cons a w ih =>
    rw [book,paid_join,sub_sub_cancel]
    refine ⟨?_,?_⟩
    · rw [funded_iff (hx j)]
      intro u v e
      have h := hp _ (hw.2 [] a w rfl (fun _ => u.length)) j
      change run (x j) ((L j i a).take u.length) ≤ B at h
      rwa [e,List.take_left] at h
    · let y := Q.balances L x i [a]
      have he : y j = run (x j) (L j i a) := by simp [y,balances,book]
      rw [← he]
      apply ih (Q.balances_nn L hx i [a])
      constructor
      · intro u v e
        have h := hw.1 ([a]++u) v (by simp [e])
        rw [balances_join] at h
        exact h
      · intro u b v e k
        have h := hw.2 ([a]++u) b v (by simp [e]) k
        rw [balances_join,last_append] at h
        exact h

end RenewableSelfRevision.Markov.Law
