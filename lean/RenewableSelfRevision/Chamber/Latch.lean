import RenewableSelfRevision.Chamber.Window

/-! A prepaid register can follow the relevant coordinates through
a refill without a last, self-defeating debit. A hidden debit or an
overflow makes the certificate unavailable. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

structure Reading (I J : Type) where
  work : ℕ
  active : Option I
  damage : J → ℕ

def visible (x : State I J) : Reading I J := ⟨x.work,x.active,x.damage⟩

inductive Mark (J : Type)
  | fuel
  | harm (j : J)
  | repair (j : J)
  | fail
  | silent
  | stop

def signal : Event I J O → Mark J
  | .reaction .input => .fuel
  | .reaction (.harm j) => .harm j
  | .reaction (.repair j) => .repair j
  | .reaction .fail => .fail
  | .reaction (.loss _) | .reaction .decay => .silent
  | _ => .stop

def countMark : Mark J → ℕ
  | .silent => 0
  | _ => 1

def applyMark (p : Price I J O) (v : Reading I J) : Mark J → Reading I J
  | .fuel => {v with work := v.work+1}
  | .harm j => {v with damage := Function.update v.damage j (v.damage j + 1)}
  | .repair j => {v with damage := Function.update v.damage j (v.damage j - 1), work := v.work - (v.active.elim 0 (p.repair j))}
  | .fail => {v with active := none}
  | _ => v

def follow (p : Price I J O) (v : Reading I J) : List (Mark J) → Reading I J
  | [] => v
  | e::l => follow p (applyMark p v e) l

theorem single_mark (h : Enabled C p s) (hm : signal s.e ≠ .stop) :
    applyMark p (visible s.src) (signal s.e) = visible (out p s) := by
  obtain ⟨z,c,e⟩ := s
  change signal e ≠ .stop at hm
  have ha : z.active = some c := h.token
  cases e with
  | instruction => exact absurd rfl hm
  | reaction a =>
    cases a <;> first | exact absurd rfl hm | rfl | simp [visible,applyMark,signal,ha,
      out,input,cost,fee,edit,react]

def checked (p : Price I J O) (capacity : ℕ) (v : Reading I J)
    (log : List (Mark J)) : Option (Reading I J) :=
  if .stop ∈ log ∨ capacity < (log.map countMark).sum then none else some (follow p v log)

theorem exact_monitor (h : Steps C p x w y) (m : ℕ) :
    let l := w.map (fun s => signal s.e)
    checked p m (visible x) l =
      if .stop ∈ l ∨ m < (l.map countMark).sum then none else some (visible y) := by
  dsimp only [checked]
  split
  · rfl
  rename_i h'
  have hn := not_or.mp h' |>.1
  clear h'
  congr 1
  induction h with
  | nil => rfl
  | cons ok _ ih =>
    rw [List.map_cons,List.mem_cons] at hn
    rw [List.map_cons,follow,single_mark ok (Ne.symm (not_or.mp hn).1)]
    exact ih (not_or.mp hn).2

theorem paid_refill_monitor (p : Price I J O) {c : I} (hx : Bounded C x) (hl : Live C x)
    (ha : x.active = some c) {n m : ℕ} (ht : x.work+n ≤ C.work) (hm : n ≤ m) :
    checked p m (visible x) ((filling (O:=O) x c n).map (fun s => signal s.e)) =
      some (visible (atWork x (x.work+n))) := by
  rw [exact_monitor (refill p hx hl ha ht).1]
  have he (z : State I J) (k) :
      ((filling (O:=O) z c k).map (fun s => signal s.e)) = List.replicate k .fuel := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => rw [filling,List.map_cons,List.replicate_succ,ih]; rfl
  simp [he,List.mem_replicate,countMark,Nat.not_lt.mpr hm]

end RenewableSelfRevision.Chamber
