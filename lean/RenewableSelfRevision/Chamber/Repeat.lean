import RenewableSelfRevision.Chamber.Trial

/-! No internal reset or new compartment between cycles. Every successful
leg begins at the preceding physical endpoint. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace TestRun

def endpoint : Bool → ℕ → Bool
  | c, 0 => c
  | c, n+1 => endpoint (!c) n

def trace : Bool → ℕ → List Entry
  | _, 0 => []
  | c, n+1 => cycle c ++ trace (!c) n

def mass (a t b g : ℝ) : Bool → List Bool → ℝ
  | _, [] => 1
  | c, e::es => weight (clocks e b g) a t (cycle c) * mass a t b g (!c) es

theorem drive (c : Bool) (n : ℕ) :
    Steps bounds price (readySet c) (trace c n) (readySet (endpoint c n)) := by
  induction n generalizing c with
  | zero => exact .nil _
  | succ n ih => exact (all_paid c).append (ih (!c))

theorem cycle_count (c : Bool) :
    tally takes (cycle c) = 8 ∧ tally (physical price) (cycle c) = 7 ∧
    tally (billed price .control) (cycle c) = 1 ∧ tally copies (cycle c) = 1 ∧
    tally promoted (cycle c) = 1 ∧ tally built (cycle c) = 1 := by
  simp [tally,takes,input,cycle,complete,change,before,move,fixDuty,rebuild,recover,
    promoted,built,copies,physical,price,fee,billed]

theorem tally_add (f : Entry → ℕ) (l k : List Entry) :
    tally f (l++k) = tally f l + tally f k := by simp [tally]

theorem exact_repeats (c : Bool) (n : ℕ) :
    tally takes (trace c n) = 8*n ∧ tally (physical price) (trace c n) = 7*n ∧
    tally (billed price .control) (trace c n) = n ∧ tally copies (trace c n) = n ∧
    tally promoted (trace c n) = n ∧ tally built (trace c n) = n := by
  induction n generalizing c with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have := cycle_count c
    specialize ih (!c)
    simp only [trace,tally_add]
    omega

def dominates (a b g : ℝ) :=
  ∀ (e : Bool) (z : Config bounds) (v : Command),
    let f := hazard bounds price mix (clocks e b g) v z.val
    (∑ l, f l ≤ a) ∧ (∀ l, 0 ≤ chances a f l) ∧ ∑ l, chances a f l = 1

theorem renewable {b g : ℝ} (hb : 0 < b) (hg : 0 < g) :
    ∃ a : ℝ, 0 < a ∧ dominates a b g ∧
      ∀ (c : Bool) (es : List Bool) (t : ℝ), 0 < t →
        0 < mass a t b g c es ∧
        Steps bounds price (readySet c) (trace c es.length) (readySet (endpoint c es.length)) ∧
        tally promoted (trace c es.length) = es.length ∧
        tally built (trace c es.length) = es.length ∧
        ∀ e, canStage bounds price mix (clocks e b g) (readySet (endpoint c es.length)) := by
  obtain ⟨a,ha,hu⟩ := dominates_all bounds price mix (fun e => clocks e b g)
    (fun c => (legal_mix c).1) (fun e => kinetic e hb.le hg.le)
  refine ⟨a,ha,hu,?_⟩
  intro c es t ht
  obtain ⟨_,_,_,_,hc,hr⟩ := exact_repeats c es.length
  refine ⟨?_,drive c _,hc,hr,fun e => enough _ _ hb⟩
  clear * - ha ht hb hg
  induction es generalizing c with
  | nil => exact one_pos
  | cons e es ih =>
    exact mul_pos (weight_pos ha ht (rates_cycle c e hb hg)) (ih (!c))

end TestRun
end RenewableSelfRevision.Chamber
