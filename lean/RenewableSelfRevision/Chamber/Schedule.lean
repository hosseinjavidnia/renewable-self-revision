import RenewableSelfRevision.Chamber.Protected

/-! A prescribed reaction branch under a clock dominating all departure
rates. A step requiring positive-rate filling can be assigned a strictly
positive share of the available time, however many such steps occur.
Instruction durations are treated separately. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}
open Predictor Real

structure Slot (I J : Type) where
  rates : Rates I J
  command : Command
  label : Label I J

variable {q : I → I → ℝ} {a D : ℝ} {u : List (Slot I J)}
def clockWeight (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ)
    (t : Slot I J) (r : Step I J O) :=
  hazard C p q t.rates t.command r.src t.label

def branch (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ) (a D : ℝ)
    (u : List (Slot I J)) (w : List (Step I J O)) :=
  poisson (a*D) u.length * (List.zipWith (fun t r => clockWeight C p q t r / a) u w).prod

def respects (p : Price I J O) (q : I → I → ℝ)
    (t : Slot I J) (r : Step I J O) :=
  r.e = .reaction t.label ∧ 0 < rate q t.rates t.command r.c t.label ∧
  cost p r.c r.e = fee p r.c t.label

theorem positive_branch (ha : 0 < a) (ht : 0 < D) (h : Steps C p x w y)
    (hw : List.Forall₂ (respects p q) u w) : 0 < branch C p q a D u w := by
  apply mul_pos
  · unfold poisson
    positivity
  induction h generalizing u with
  | nil => cases hw; exact one_pos
  | @cons r _ _ hr _ ih =>
    cases hw with
    | @cons t _ us _ hc htail =>
      rw [List.zipWith_cons_cons,List.prod_cons]
      refine mul_pos (div_pos ?_ ha) (ih htail)
      have hh : Enabled C p ⟨r.src,r.c,.reaction t.label⟩ := by
        rw [← hc.1]
        exact hr
      rw [clockWeight,enabled_rate _ _ _ _ hh]
      exact hc.2.1

theorem carries (h : List.Forall₂ (respects p q) u w) :
    List.Forall₂ (respects p q) u (w.map eraseSpare) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem accessible_after_deletion {i : I} (ha : 0 < a) (ht : 0 < D)
    (h : Steps C p x w y) (hs : x.spare = some i)
    (hn : ∀ r ∈ w, ¬ requiresSpare r.e)
    (hw : List.Forall₂ (respects p q) u w) :
    0 < branch C p q a D u w ∧
    0 < branch C p q a D u (w.map eraseSpare) ∧
    Steps C p (remove x) (w.map eraseSpare) (remove y) := by
  have he := (protected_path h hs hn).1
  exact ⟨positive_branch ha ht h hw,positive_branch ha ht he (carries hw),he⟩

end RenewableSelfRevision.Chamber
