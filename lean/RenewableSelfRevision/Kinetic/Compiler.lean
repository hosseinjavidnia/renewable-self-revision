import RenewableSelfRevision.Kinetic.Batch

noncomputable section
namespace RenewableSelfRevision.Kinetic.Bench
open Chamber Set
open scoped Classical

variable {n m w u : ℕ} {f : Bool → ℕ} {r p : ℝ} {e : Outcome}

def rates (r p : ℝ) : Rates Unit Unit :=
  ⟨fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 1,
    fun _ => r,fun _ => p,1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,0,1,1⟩

def types (_ _ : Unit) : ℝ := 1

theorem kinetics (hr : 0 < r) (hp : p ∈ Ioo (0:ℝ) 1) :
    Kinetics (rates r p) := by
  constructor <;> simp [rates,hr.le,hp.1.le,hp.2.le]

def command (l : Label Unit Unit) : Command :=
  match l with
  | .copy _ => .build
  | .load _ => .load
  | .quench => .quench
  | .probe _ _ => .test
  | .readout => .sense
  | _ => .wait

def desired (r p : ℝ) (l : Label Unit Unit) :=
  match l with
  | .copy _ | .load _ | .quench | .readout | .fail => (1:ℝ)
  | .probe _ b => r*(if b then p else 1-p)
  | _ => 0

theorem expressed {x : Cell} {l : Label Unit Unit}
    (h : Enabled (cap n m) (charges m) ⟨x,(),.reaction l⟩) (r p : ℝ) :
    hazard (cap n m) (charges m) types (rates r p) (command l) x l = desired r p l := by
  rw [enabled_rate _ _ _ _ h]
  cases l <;> simp [rates,rate,command,desired,types]

theorem competition (x : Cell) (r p : ℝ) (a : Command) (l : Label Unit Unit)
    (hu : a ≠ command l) (hl : l ≠ .fail) :
    hazard (cap n m) (charges m) types (rates r p) a x l = 0 := by
  unfold hazard
  split
  · rfl
  split
  · cases l <;> simp_all [rates,rate,command]
  rfl

theorem history (r : List Outcome) (f : Bool → ℕ) (b : Bool) :
    finish r f b = f b + (r.map (fun x => if x = some b then 1 else 0)).sum := by
  induction r generalizing f with
  | nil => simp [finish]
  | cons x r ih =>
    rw [finish,ih,List.map_cons,List.sum_cons,tally]
    split <;> omega

def ledger (w : Precision.Tapes n) :=
  List.ofFn (fun i => some (Precision.report (w i)))

theorem reads (w : Precision.Tapes n) :
    finish (ledger w) 0 true = ∑ i, if Precision.report (w i) then (1:ℕ) else 0 := by
  simp [history,ledger,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem installed (w : Precision.Tapes n) (m : ℕ) :
    Steps (cap n m) (charges m) (initial n m)
      (build n m :: word m (ledger w) 0 0)
      (ready 0 (n*m) (finish (ledger w) 0)) ∧ available n m (ledger w) 0 0 := by
  have he := batch m (ledger w)
  rwa [show (ledger w).length = n by simp [ledger]] at he

end RenewableSelfRevision.Kinetic.Bench
