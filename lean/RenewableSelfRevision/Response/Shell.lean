import RenewableSelfRevision.Response.Ledger

namespace RenewableSelfRevision.Response.Ledger

def checks (W : ℤ) (M : Bool → ℤ) (x : State) (e : Input) : Prop :=
  (∀ i, ready (x i).z (e i).a) ∧
  (ordinary (e false).a) ∧
  (∀ i, 0 ≤ (e i).physical ∧ 0 ≤ (e i).learn ∧ 0 ≤ (e i).control) ∧
  (∀ i, (e i).physical+(e i).learn+(e i).control ≤ (x i).work) ∧
  (∀ i, (e i).fuel = 0 ∨ ((e i).fuel = 1 ∧ (x i).work < W)) ∧
  (∀ i, cap W (M i) (advance x e i)) ∧
  ((x true).failed = true → (e true).a = .none ∨ (e true).a = .dispose) ∧
  ((x true).z.shell = 0 → (e true).a = .none ∨ (e true).a = .spawn) ∧
  ((x true).z.shell = 0 ∨ (x true).failed = true →
    (e true).fuel = 0 ∧ (e true).physical = 0 ∧ (e true).learn = 0 ∧
    (e true).control = 0 ∧ (e true).resize = 0) ∧
  ((e true).a = .spawn ∨ (e true).a = .copy ∨ (e true).a = .prepare →
    (x false).z.active = 1 ∧ 0 < (e false).physical) ∧
  ((e true).a = .dispose →
    (e true).fuel = 0 ∧ (e true).physical = 0 ∧ (e true).learn = 0 ∧
    (e true).control = 0 ∧ (e true).resize = 0 ∧ 0 < (e false).physical)

instance readyDecidable (x : Occupied) (a : Act) : Decidable (ready x a) := by
  cases a <;> unfold ready <;> infer_instance
instance capDecidable (W M : ℤ) (x : Tray) : Decidable (cap W M x) := by
  unfold cap
  infer_instance
instance checkDecidable (W : ℤ) (M : Bool → ℤ) (x : State) (e : Input) :
    Decidable (checks W M x e) := by unfold checks ordinary;infer_instance

theorem checked {W : ℤ} {M : Bool → ℤ} {x : State} {e : Input}
    (h : checks W M x e) : Guards W M x e := by
  obtain ⟨a,b,c,d,e',f,g,h',i,j,k⟩ := h
  exact ⟨a,b,c,d,e',f,g,h',i,j,k⟩

def feasible (W : ℤ) (M : Bool → ℤ) (x : State) : List Input → Prop
  | [] => ∀ i, cap W (M i) (x i)
  | e::l => checks W M x e ∧ feasible W M (advance x e) l

instance feasibleDecidable (W : ℤ) (M : Bool → ℤ) (x : State) :
    (l : List Input) → Decidable (feasible W M x l)
  | [] => by unfold feasible; infer_instance
  | e::l => by
    unfold feasible
    letI := feasibleDecidable W M (advance x e) l
    infer_instance

def log (x : State) : List Input → List Frame
  | [] => []
  | e::l => (x,e)::log (advance x e) l

def endState (x : State) : List Input → State
  | [] => x
  | e::l => endState (advance x e) l

theorem path {W : ℤ} {M : Bool → ℤ} {x : State} {l : List Input}
    (h : feasible W M x l) : Run W M x (log x l) (endState x l) := by
  induction l generalizing x with
  | nil => exact .start h
  | cons e l ih => exact .more (checked h.1) (ih h.2)

def idle : Order := ⟨.none,0,0,0,0,0⟩
def tickWork (a : Act) (c : ℤ) := {idle with a := a,physical := c}
def fuel : Order := {idle with fuel := 1}
def pair (host unit : Order) : Input := fun b => if b then unit else host
def starter (a : Act) := pair (tickWork .none 1) (tickWork a 0)

def initial : State := fun b => if b then ⟨blank,0,0,false⟩
  else ⟨⟨0,1,0,0,1,0⟩,8,0,false⟩

def agenda : List Input :=
  [starter .spawn] ++ List.replicate 8 (pair idle fuel) ++ [
    starter .copy,starter .prepare,
    pair {idle with learn := 1} idle,
    pair {idle with control := 1} {idle with learn := 1,resize := 1},
    pair idle (tickWork .renew 2),pair idle (tickWork .build 1),
    pair idle (tickWork .load 1),pair idle (tickWork .probe 1),
    pair idle (tickWork .promote 1),
    pair {idle with control := 1,resize := 1} idle,
    starter .dispose] ++ List.replicate 7 (pair fuel idle)

def limit : Bool → ℤ := fun _ => 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem admitted : Run 8 limit initial (log initial agenda) (endState initial agenda) :=
  path (by decide)

set_option maxRecDepth 8192 in
theorem exported :
    let l := log initial agenda
    let y := endState initial agenda
    (y false).work = 8 ∧ (y true).work = 0 ∧
    (y false).slots = 1 ∧ (y true).slots = 0 ∧ (y true).z = blank ∧
    sum l (fun x e => drop (e true).a (x true).work) = 1 ∧
    sum l (fun x e => drop (e true).a (x true).slots) = 1 ∧
    sum l (fun x e => exports (x true).z (e true).a) = 6 ∧
    sum l (fun _ e => imports (e true).a) = 6 := by decide

end RenewableSelfRevision.Response.Ledger
