import RenewableSelfRevision.HistoricalTransitionAudit.Intervention
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate

namespace RenewableSelfRevision.HistoricalTransitionAudit.Capacity

/-- Both coordinates in each identical pair carry the displayed stock. -/
structure Meter where
  e : ℕ
  q : ℕ
  u : ℕ
  w : ℕ
  f : ℕ

def step (b : Bool) (x : Meter) : Meter :=
  let e := x.e-1
  let g := min 2 (12-e)
  let a := min 1 (6-x.q)
  let r := if b then min 1 (5-x.u) else 0
  ⟨e+g,x.q+a,x.u+r,x.w+1+7-g-2*a-2*r,x.f+1⟩

def ready (x : Meter) := 1<x.e ∧ 0<x.q

def start (d : ℕ) (x : Meter) : Meter :=
  ⟨x.e-4*d,x.q,x.u-d,x.w+6*d,x.f⟩

def enabled (b : Bool) (d : ℕ) (x : Meter) :=
  d ≤ x.u ∧
  ∀ i : Fin 4, ready ((step b)^[i.val] (start d x))

def cycle (b : Bool) (d : ℕ) (x : Meter) : Meter :=
  let y := (step b)^[4] (start d x)
  ⟨y.e,y.q-4,y.u,y.w+8,y.f⟩

def core (u w f : ℕ) : Meter := ⟨12,2,u,w,f⟩

theorem steady (b : Bool) (w f : ℕ) :
    enabled b 0 (core 5 w f) ∧ cycle b 0 (core 5 w f)=core 5 (w+28) (f+4) := by
  cases b <;> refine ⟨⟨by simp [core],?_⟩,?_⟩
  all_goals first
    | intro i; fin_cases i <;> simp [ready,Function.iterate_succ_apply,core,start,step]
    | simp [cycle,Function.iterate_succ_apply,core,start,step]

theorem restored (w f : ℕ) :
    enabled true 1 (core 5 w f) ∧ cycle true 1 (core 5 w f)=core 5 (w+28) (f+4) := by
  refine ⟨⟨by simp [core],?_⟩,?_⟩
  · intro i
    fin_cases i <;> simp [ready,Function.iterate_succ_apply,core,start,step]
  · simp [cycle,Function.iterate_succ_apply,core,start,step]

theorem used (u w f : ℕ) :
    (enabled false 1 (core u w f) ↔ 0<u) ∧
    cycle false 1 (core u w f)=core (u-1) (w+30) (f+4) := by
  refine ⟨⟨fun h => h.1,fun h => ⟨h,?_⟩⟩,?_⟩
  · intro i
    fin_cases i <;> simp [ready,Function.iterate_succ_apply,core,start,step]
  · simp [cycle,Function.iterate_succ_apply,core,start,step]

theorem stock (w f n : ℕ) :
    (cycle false 1)^[n] (core 5 w f)=core (5-n) (w+n*30) (f+n*4) ∧
    (enabled false 1 ((cycle false 1)^[n] (core 5 w f)) ↔ n<5) := by
  suffices hh : (cycle false 1)^[n] (core 5 w f)=core (5-n) (w+n*30) (f+n*4) by
    refine ⟨hh,?_⟩
    rw [hh,(used _ _ _).1]
    omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,(used _ _ _).2]
    congr 1 <;> omega

end RenewableSelfRevision.HistoricalTransitionAudit.Capacity
