import RenewableSelfRevision.Chamber.Matter
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Gross material conservation alone cannot detect an incorrect transfer
between the kit, the staged token and the active seat. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def tally (f : Step I J O → ℕ) (l : List (Step I J O)) := (l.map f).sum

def copies (r : Step I J O) : ℕ := match r.e with
  | .reaction (.copy _) => 1
  | _ => 0
def lost (r : Step I J O) : ℕ := match r.e with
  | .reaction (.loss _) => 1
  | _ => 0
def discarded (r : Step I J O) : ℕ := match r.e with
  | .reaction (.discard _) => 1
  | _ => 0
def promoted (r : Step I J O) : ℕ := match r.e with
  | .reaction (.promote _) => 1
  | _ => 0
def failed (r : Step I J O) : ℕ := match r.e with
  | .reaction .fail => 1
  | _ => 0
def built (r : Step I J O) : ℕ := match r.e with
  | .reaction .rebuild => 1
  | _ => 0
def decayed (r : Step I J O) : ℕ := match r.e with
  | .reaction .decay => 1
  | _ => 0
def loaded (r : Step I J O) : ℕ := match r.e with
  | .reaction (.load _) => 1
  | _ => 0
def emptied (r : Step I J O) : ℕ :=
  (r.src.pocket && !(edit r.src r.e).pocket).toNat

theorem single (h : Enabled C p s) :
    let a := s.src
    let b := out p s
    b.spare.isSome.toNat + lost s + discarded s + promoted s =
      a.spare.isSome.toNat + copies s ∧
    b.active.isSome.toNat + failed s = a.active.isSome.toNat ∧
    b.kit.toNat + promoted s + decayed s = a.kit.toNat + built s ∧
    b.pocket.toNat + emptied s = a.pocket.toNat + loaded s := by
  obtain ⟨z,c,e⟩ := s
  have ha := h.token
  have hg := h.enabledFrom
  clear h
  change z.active = some c at ha
  change enabled z e at hg
  cases e with
  | instruction =>
    cases hp : z.pocket <;> simp [out,edit,hp,lost,discarded,promoted,copies,failed,built,
      decayed,loaded,emptied]
  | reaction r =>
    cases r <;> simp only [enabled,guard] at hg <;>
      simp_all [out,edit,react,lost,discarded,promoted,copies,failed,built,
        decayed,loaded,emptied]

theorem four_ledgers (h : Steps C p x w y) :
    y.spare.isSome.toNat + tally lost w + tally discarded w + tally promoted w =
      x.spare.isSome.toNat + tally copies w ∧
    y.active.isSome.toNat + tally failed w = x.active.isSome.toNat ∧
    y.kit.toNat + tally promoted w + tally decayed w = x.kit.toNat + tally built w ∧
    y.pocket.toNat + tally emptied w = x.pocket.toNat + tally loaded w := by
  induction h with
  | nil => simp [tally]
  | cons ok _ ih =>
    have he := single ok
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    dsimp only at he
    omega

end RenewableSelfRevision.Chamber
