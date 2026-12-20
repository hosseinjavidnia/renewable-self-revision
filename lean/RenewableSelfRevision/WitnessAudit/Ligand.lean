import RenewableSelfRevision.WitnessAudit.Phase

namespace RenewableSelfRevision.WitnessAudit.Ligand
inductive Tick where
  | receive | wash | bind | release | exportUnit | other

structure Stock where
  free : ℕ
  bound : Bool
  sent : ℕ
  imports : ℕ

def enabled (s : Stock) : Tick → Prop
  | .wash => 0 < s.free
  | .bind => 0 < s.free ∧ s.bound = false
  | .release | .exportUnit => s.bound = true
  | _ => True

def move (s : Stock) : Tick → Stock
  | .receive => {s with free := s.free+1, imports := s.imports+1}
  | .wash => {s with free := s.free-1, sent := s.sent+1}
  | .bind => {s with free := s.free-1, bound := true}
  | .release => {s with free := s.free+1, bound := false}
  | .exportUnit => {s with sent := s.sent+1, bound := false}
  | .other => s

def balanced (s : Stock) := s.free+s.bound.toNat+s.sent = s.imports
theorem preserve (s : Stock) (i : Tick) (h : balanced s) (hi : enabled s i) :
    balanced (move s i) := by
  rcases s with ⟨n,f,b,a⟩
  cases f <;> cases i <;> simp_all [balanced,enabled,move] <;> omega

def mature (i : Tick) := i = .receive ∨ i = .wash ∨ i = .other
theorem frozen (s : Stock) (w : List Tick) (h : ∀ i ∈ w, mature i) :
    (w.foldl move s).bound = s.bound := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    rw [List.foldl_cons,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rcases h i List.mem_cons_self with rfl|rfl|rfl <;> rfl
end RenewableSelfRevision.WitnessAudit.Ligand
