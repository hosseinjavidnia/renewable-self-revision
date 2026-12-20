import RenewableSelfRevision.Commit.Paid
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace

open RenewableSelfRevision.Chamber
namespace Line


def token (c : Bool) : Option Bool → I
  | none => (c,.instruction .control 1 0)
  | some b => (c,.reaction (.probe (!c) b))

def pad (c : Bool) (k : ℕ) : List I :=
  List.replicate k (c,.instruction .control 1 0)

def response (c : Bool) (e : Option Bool) (i j : ℕ) :=
  beginning c ++ pad c 1 ++ supply c i ++ [token c e] ++ supply c j ++ pad c (i+j)

def pending (c : Bool) (e : Option Bool) : Z :=
  {startCell c with
    spare := some (!c)
    work := 1998
    pocket := e.isNone
    trial := fun a b => if a = (!c) ∧ e = some b then 1 else 0}

theorem packet_limits {i j : ℕ} (h : 1999 + i ≤ 2000)
    (h' : 1999+i-1+j ≤ 2000) :
    i ≤ 1 ∧ i+j ≤ 2 ∧ 1999+i-1+j-(i+j) = 1998 := by omega

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem reached (c : Bool) (e : Option Bool) {i j : ℕ} (hi : i ≤ 1) (hj : i+j ≤ 2) :
    let v := response c e i j
    affordable (startCell c) v ∧ same (finish (startCell c) v) (pending c e) := by
  have hj₂ : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  all_goals cases c <;>
    rcases e with _|(_|_) <;> decide

theorem same_read (c : Bool) (e : Option Bool) :
    let w := eval c ++ supply c 10
    affordable (pending c e) w ∧
    same (finish (pending c e) w) {pending c e with work := 2000} := by
  cases c <;> rcases e with _|(_|_) <;> decide

theorem normalized (c : Bool) (e : Option Bool) {i j : ℕ} (hi : i ≤ 1) (hj : i+j ≤ 2) :
    Steps (cap 0) feeTable (startCell c)
      (expand (startCell c) (response c e i j) ++
         expand (pending c e) (eval c ++ supply c 10))
      {pending c e with work := 2000} := by
  have hx := legal (reached c e hi hj).1
  have hy := legal (same_read c e).1
  rw [agree (reached c e hi hj).2] at hx
  rw [agree (same_read c e).2] at hy
  exact hx.append hy

theorem monitored (c : Bool) (e : Option Bool) :
    let y := finish (pending c e) (eval c)
    y.work = 1990 ∧
    checked feeTable 10 (visible y)
      ((filling (O:=ℕ) y c 10).map (fun s => signal s.e)) =
      some (visible (atWork y 2000)) := by
  intro y
  have hh : check y ∧ y.work = 1990 ∧ y.active = some c ∧ (∀ j, y.damage j < 2) := by
    unfold y;cases c <;> rcases e with _|(_|_) <;> decide
  obtain ⟨hb,hw,ha,hl⟩ := hh
  have hp := paid_refill_monitor feeTable (file hb) ⟨by rw [ha];rfl,fun _ _ => hl _⟩ ha
    (n:=10) (m:=10) (by simp [cap,hw]) le_rfl
  rw [hw] at hp
  exact ⟨hw,hp⟩

end Line
end RenewableSelfRevision.Commit
