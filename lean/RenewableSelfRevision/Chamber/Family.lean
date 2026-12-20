import RenewableSelfRevision.Chamber.Refill

/-! A compartment with one damage coordinate, two constructor types
and a bounded assay register. Copying produces the opposite type.
The cue is an actual paid probe, not the hidden environment. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
namespace TestRun
abbrev Z := State Bool Unit
abbrev Entry := Step Bool Unit Unit
abbrev Act := Event Bool Unit Unit

def bounds : Capacity Bool Unit := ⟨8,1,fun _ => 2,fun _ _ => 1,Set.univ⟩
def price : Price Bool Unit Unit :=
  ⟨fun _ _ => 1,fun _ => 1,fun _ => 1,1,1,1,fun _ => 1,1,1,1,1,fun _ => 1,fun _ => 0⟩

theorem charges : Charged price := by constructor <;> intros <;> exact Nat.one_pos

def mix (c i : Bool) : ℝ := if i = !c then 1 else 0

def catalytic (i e : Bool) : ℝ := if i = e then 3 else 1/3

theorem cat_pos (i e : Bool) : 0 < catalytic i e := by
  unfold catalytic
  split <;> norm_num

def clocks (e : Bool) (b g : ℝ) : Rates Bool Unit where
  input _ := 1
  harm _ _ := 1
  repair _ i := catalytic i e
  build _ := b
  load _ := 1
  probe i := catalytic i e + 1
  success i := if i = e then 3/4 else 1/4
  quench := 1
  loss _ := 1
  discard _ := 1
  promote _ := 1
  rebuild _ := g
  close := 1
  decay := 1
  fail := 1
  sense := 1

theorem legal_mix (c : Bool) : (∀ i, 0 ≤ mix c i) ∧ ∑ i, mix c i = 1 := by
  cases c <;> simp [mix]

theorem kinetic (e : Bool) {b g : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) :
    Kinetics (clocks e b g) := by
  constructor <;> intros <;> simp [clocks,hb,hg]
  · exact (cat_pos _ _).le
  · exact add_nonneg (cat_pos _ _).le zero_le_one
  split <;> norm_num

def cell (c : Bool) (w d : ℕ) (s : Option Bool := none) (kit : Bool := true)
    (loaded : Bool := false) (seen : Bool := false) : Z :=
  ⟨some c,s,kit,loaded,w,fun _ => d,fun i v =>
    if seen && v && (i == (!c)) then 1 else 0,0⟩

/-- After promotion the evidence still concerns the new constructor. -/
def moved (c : Bool) (w d : ℕ) : Z :=
  ⟨some c,none,false,false,w,fun _ => d,fun i v => if v && (i == c) then 1 else 0,0⟩

def readySet (c : Bool) := cell c 8 1
def target (c : Bool) := cell c 0 0
def installed (c : Bool) := moved c 3 1
def prepared (c : Bool) := cell c 4 1 (some (!c)) true false true

def before (c : Bool) : List Entry :=
  [⟨readySet c,c,.reaction (.copy (!c))⟩,
   ⟨cell c 7 1 (some (!c)),c,.reaction (.load (!c))⟩,
   ⟨cell c 6 1 (some (!c)) true true,c,.instruction .control 0 ()⟩,
   ⟨cell c 5 1 (some (!c)) true true,c,.reaction (.probe (!c) true)⟩]

def move (c : Bool) : Entry := ⟨prepared c,c,.reaction (.promote (!c))⟩
def fixDuty (c : Bool) : Entry := ⟨installed c,c,.reaction (.repair ())⟩
def rebuild (c : Bool) : Entry := ⟨moved c 2 0,c,.reaction .rebuild⟩
def change (c : Bool) := before c ++ [move c,fixDuty (!c)]
def complete (c : Bool) := change c ++ [rebuild (!c)]

def recover (c : Bool) : List Entry :=
  [⟨target c,c,.reaction .input⟩,⟨cell c 1 0,c,.reaction .input⟩,
   ⟨cell c 2 0,c,.reaction .input⟩,⟨cell c 3 0,c,.reaction .input⟩,
   ⟨cell c 4 0,c,.reaction .input⟩,⟨cell c 5 0,c,.reaction .input⟩,
   ⟨cell c 6 0,c,.reaction .input⟩,⟨cell c 7 0,c,.reaction .input⟩,
   ⟨cell c 8 0,c,.reaction (.harm ())⟩]
def cycle (c : Bool) := complete c ++ recover (!c)

def action : Act → Command
  | .reaction (.copy _) => .build
  | .reaction (.load _) => .load
  | .reaction (.probe _ _) => .test
  | .reaction (.promote _) => .promote
  | .reaction .rebuild => .rebuild
  | _ => .wait

def rated (r : Rates Bool Unit) (s : Entry) : Prop :=
  match s.e with
  | .reaction l => 0 < rate mix r (action s.e) s.c l
  | .instruction .. => True

def runs (r : Rates Bool Unit) (x : Z) (w : List Entry) (y : Z) :=
  Steps bounds price x w y ∧ ∀ s ∈ w, rated r s

end TestRun
end RenewableSelfRevision.Chamber
