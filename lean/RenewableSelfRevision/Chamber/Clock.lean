import RenewableSelfRevision.Chamber.Schedule

/-! A common finite opportunity clock for the active physical phases.
Bound the number of paid instructions by the number of actual inputs
and the starting stock. No assumption on minimum instruction duration. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}
open Predictor Real Finset

def chances {U : Type} [Fintype U] (a : ℝ) (r : U → ℝ) : Option U → ℝ
  | none => 1 - (∑ e, r e)/a
  | some e => r e / a

theorem proper {U : Type} [Fintype U] (a : ℝ) (r : U → ℝ)
    (ha : 0 < a) (hn : ∀ i, 0 ≤ r i) (hs : ∑ i, r i ≤ a) :
    (∀ i, 0 ≤ chances a r i) ∧ ∑ i, chances a r i = 1 := by
  constructor
  · intro i
    cases i with
    | none => exact sub_nonneg.mpr ((div_le_iff₀ ha).mpr (by simpa using hs))
    | some e => exact div_nonneg (hn e) ha.le
  rw [Fintype.sum_option]
  simp only [chances,← Finset.sum_div]
  ring

theorem dominates_all {F : Type} [Fintype F] [Fintype I] [Fintype J]
    (C : Capacity I J) (p : Price I J O) (q : I → I → ℝ)
    (r : F → Rates I J) (hq : ∀ i j, 0 ≤ q i j) (h : ∀ i, Kinetics (r i)) :
    ∃ a : ℝ, 0 < a ∧ ∀ (i : F) (z : Config C) (v : Command),
    let f := hazard C p q (r i) v z.val
    (∑ e, f e ≤ a) ∧ (∀ e, 0 ≤ chances a f e) ∧ ∑ e, chances a f e = 1 := by
  let f (z : F × Config C × Command) :=
    ∑ e, hazard C p q (r z.1) z.2.2 z.2.1.val e
  have hn : ∀ z, 0 ≤ f z := fun z =>
    sum_nonneg fun _ _ => hazard_nn q _ _ hq (h _) _
  have hs : 0 ≤ ∑ z, f z := sum_nonneg fun _ _ => hn _
  have ha := add_pos_of_nonneg_of_pos hs zero_lt_one
  refine ⟨_,ha,?_⟩
  intro i x v
  have hu : f (i,x,v) ≤ (∑ z, f z) + 1 :=
    (single_le_sum (f:=f) (fun j _ => hn j) (mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨hu,proper _ _ ha (fun e => hazard_nn _ _ _ hq (h _) e) hu⟩

def jumped (s : Step I J O) := match s.e with
  | .reaction _ => 1
  | .instruction .. => (0:ℕ)
def issuedOne (s : Step I J O) := match s.e with
  | .reaction _ => 0
  | .instruction .. => (1:ℕ)

theorem split_length (w : List (Step I J O)) :
    w.length = tally jumped w + tally issuedOne w ∧ tally takes w ≤ tally jumped w := by
  induction w with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons s l ih =>
    simp only [List.length_cons,tally,List.map_cons,List.sum_cons] at ih ⊢
    obtain ⟨x,c,e⟩ := s
    cases e with
    | instruction => simp only [jumped,issuedOne,takes,input]; omega
    | reaction r => cases r <;> simp only [jumped,issuedOne,takes,input] <;> omega

theorem finite_trace (h : Steps C p x w y) (hc : Charged p) (n : ℕ)
    (hn : tally jumped w ≤ n) : w.length ≤ x.work + 2*n := by
  have hm : tally issuedOne w ≤ x.work + tally takes w := instruction_bound h hc
  have hs := split_length w
  omega

theorem no_accumulation (hc : Charged p) (n : ℕ)
    (h : ∀ m : ℕ, ∃ l z, m ≤ List.length l ∧ Steps C p x l z ∧ tally jumped l ≤ n) : False := by
  obtain ⟨l,z,hl,hs,hn⟩ := h (x.work+2*n+1)
  have := finite_trace hs hc n hn
  omega

end RenewableSelfRevision.Chamber
