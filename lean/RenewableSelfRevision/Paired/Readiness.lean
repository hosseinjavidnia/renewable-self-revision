import RenewableSelfRevision.Paired.Law
import RenewableSelfRevision.Paired.FourPaths
import RenewableSelfRevision.Markov.Outer
import RenewableSelfRevision.Joint.Law

/-! Service is tested at every offer boundary. The two real balance
coordinates are the integer deficits from full stocks. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle Markov

def triangle := {x : Bool → ℝ | 0 ≤ x ∧ x true + x false ≤ 1}

def Design.posting (d : Design) (j : Bool) (_ : Unit) (a : d.Letter) : List ℝ :=
  [store j (d.signal () a)]

def Design.ready (d : Design) (B : ℝ) (i : Unit) (w : List d.Letter) : Prop :=
  d.law.endpoints d.posting (Law.inRegion triangle B) 0 i w

private def deficits (s : State) (j : Bool) : ℝ := if j then s.1 else s.2

private theorem triangle_test {b : ℕ} (hb : 0 < b) (s : State) :
    Law.inRegion triangle b (deficits s) ↔ Valid b s := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have eq : Valid b s ↔ deficits s true + deficits s false ≤ (b : ℝ) := by
    simp [Valid, deficits, ← Nat.cast_add]
  rw [eq]
  constructor
  · rintro ⟨x,hx,h⟩
    rw [h, h, ← mul_add]
    exact mul_le_of_le_one_right hp.le hx.2
  · intro hs
    refine ⟨fun j => deficits s j / b, ⟨?_, ?_⟩, ?_⟩
    · intro j
      exact div_nonneg (by unfold deficits; split <;> positivity) hp.le
    · rw [← add_div, div_le_one hp]
      exact hs
    · intro j
      exact (mul_div_cancel₀ _ hp.ne').symm

private theorem decrease (i : ℕ) :
    max 0 ((i : ℝ) + -1) = ((i - 1 : ℕ) : ℝ) := by
  cases i <;> simp

private theorem boundary (d : Design) {b : ℕ} (hb : 0 < b) (s t : State)
    (a : d.Letter) (w : List d.Letter)
    (h : ∀ j, max 0 (deficits s j + store j (d.signal () a)) = deficits t j) :
    d.law.endpoints d.posting (Law.inRegion triangle b) (deficits s) () (a :: w) ↔
      Valid b s ∧ d.law.endpoints d.posting (Law.inRegion triangle b) (deficits t) () w := by
  have he (u : List d.Letter) : d.law.balances d.posting (deficits s) () (a :: u) =
      d.law.balances d.posting (deficits t) () u := by
    funext j
    simp only [Law.balances, Law.book, Design.posting, List.singleton_append, Reserve.run, h]
  constructor
  · intro hw
    refine ⟨(triangle_test hb s).mp (hw [] _ rfl), fun u v e => ?_⟩
    rw [← he]
    exact hw (a :: u) v (by rw [e]; rfl)
  · rintro ⟨hs,hw⟩ (_|⟨c,u⟩) v e
    · exact (triangle_test hb s).mpr hs
    · obtain ⟨rfl,eq⟩ := List.cons.inj e
      rw [he]
      exact hw u v eq

private theorem store_signal (d : Design) (j : Bool) (a : d.Letter) :
    store j (d.signal () a) = if j then (d.debit a).1 else (d.debit a).2 := by
  cases j <;> rfl

private theorem four_endpoints {b : ℕ} (hb : 0 < b) (s : State) (w : List (Act × Bool)) :
    (design .A).law.endpoints (design .A).posting (Law.inRegion triangle b) (deficits s) () w ↔
      survives b s (w.map Prod.fst) := by
  induction w generalizing s with
  | nil => simp [Law.endpoints, Law.balances_nil, triangle_test hb, survives]
  | cons a w ih =>
    rw [boundary (design .A) hb s (step s a.1) a w, List.map_cons, survives, ih]
    intro j
    rw [store_signal]
    obtain ⟨a,z⟩ := a
    cases a <;> cases j <;> simp [design, markedDebit, deficits, fourDebit, step, decrease] <;> positivity

private theorem six_endpoints {b : ℕ} (hb : 0 < b) (s : State) (w : List JointOffer) :
    (design .D).law.endpoints (design .D).posting (Law.inRegion triangle b) (deficits s) () w ↔
      jointSurvives b s w := by
  induction w generalizing s with
  | nil => simp [Law.endpoints, Law.balances_nil, triangle_test hb, jointSurvives]
  | cons a w ih =>
    rw [boundary (design .D) hb s (jointStep s a) a w, jointSurvives, ih]
    intro j
    rw [store_signal]
    cases a <;> cases j <;> simp [design, deficits, jointDebit, jointStep, decrease] <;> positivity

/-- The extra flip for C has no effect on the acceptance event. -/
theorem ready_ABC {b : ℕ} (hb : 0 < b) (w : List (Act × Bool)) :
    ((design .A).ready b () w ↔ survives b full (w.map Prod.fst)) ∧
    ((design .B).ready b () w ↔ survives b full (w.map Prod.fst)) ∧
    ((design .C).ready b () w ↔ survives b full (w.map Prod.fst)) := by
  have h := four_endpoints hb full w
  rw [show deficits full = 0 by funext j; simp [deficits, full]] at h
  have hB : (design .B).posting = (design .A).posting := by
    funext j i a; cases j <;> rfl
  have hC : (design .C).posting = (design .A).posting := by
    funext j i a; cases j <;> rfl
  simp only [Design.ready, hB, hC]
  exact ⟨h,h,h⟩

theorem ready_DE {b : ℕ} (hb : 0 < b) (w : List JointOffer) :
    ((design .D).ready b () w ↔ jointSurvives b full w) ∧
    ((design .E).ready b () w ↔ jointSurvives b full w) := by
  have h := six_endpoints hb full w
  rw [show deficits full = 0 by funext j; simp [deficits, full]] at h
  have hE : (design .E).posting = (design .D).posting := by
    funext j i a; cases j <;> rfl
  simp only [Design.ready, hE]
  exact ⟨h,h⟩

end RenewableSelfRevision.Paired
