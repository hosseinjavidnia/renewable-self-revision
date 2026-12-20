import RenewableSelfRevision.Chamber.Stocks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Charges follow the executed prefix, irrespective of branch success.
A registered control or learning instruction and a physical jump are
disjoint labels even if the controller requests the latter. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def takes (r : Step I J O) := input r.e
def physical (p : Price I J O) (r : Step I J O) := match r.e with
  | .reaction u => fee p r.c u
  | .instruction .. => 0
def billed (p : Price I J O) (g : Kind) (r : Step I J O) := match r.e with
  | .reaction _ => 0
  | .instruction k _ o => if k = g then p.debit o else 0
def delta (p : Price I J O) (r : Step I J O) := slots p r.e

theorem single_work (h : Enabled C p s) :
    (out p s).work + physical p s + billed p .learn s + billed p .control s =
      s.src.work + takes s := by
  obtain ⟨z,c,e⟩ := s
  have hp := h.funded
  change cost p c e ≤ z.work at hp
  cases e with
  | reaction r =>
    simp only [out,physical,billed,cost,takes] at hp ⊢
    omega
  | instruction k n o =>
    cases k <;> simp [out,physical,billed,cost,takes] at hp ⊢ <;> omega

theorem work (h : Steps C p x w y) :
    y.work + tally (physical p) w + tally (billed p .learn) w + tally (billed p .control) w =
      x.work + tally takes w := by
  induction h with
  | nil => simp [tally]
  | cons ok _ ih =>
    have he := single_work ok
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem memory (h : Steps C p x w y) :
    y.occupied = x.occupied + (w.map (delta p)).sum := by
  induction h with
  | nil => simp
  | cons ok _ ih =>
    simp only [List.map_cons,List.sum_cons,out,delta] at ih ⊢
    omega

theorem credit (h : Steps C p x w y) (B : ℕ)
    (ht : B ≤ tally (physical p) w + tally (billed p .learn) w + tally (billed p .control) w) :
    B ≤ x.work + tally takes w := by
  have := work h
  omega

theorem limit_input (h : Enabled C p s) (h' : s.e = .reaction .input) :
    s.src.work < C.work := by
  have he := h.fit.1
  simp [out,h',cost,fee,input] at he
  exact he

theorem instruction_bound (h : Steps C p x w y) (hcharge : Charged p) :
    tally (fun r => match r.e with
      | .reaction _ => 0
      | .instruction .. => 1) w ≤ x.work + tally takes w := by
  apply credit h
  have le : ∀ r : Step I J O, (match r.e with
      | .reaction _ => 0
      | .instruction .. => (1:ℕ)) ≤ billed p .learn r + billed p .control r := by
    rintro ⟨z,c,e⟩
    cases e with
    | reaction => exact Nat.zero_le _
    | instruction k n o => cases k <;> simpa [billed] using hcharge.debit o
  clear h
  induction w with
  | nil => simp [tally]
  | cons r l ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    specialize le r
    omega

end RenewableSelfRevision.Chamber
