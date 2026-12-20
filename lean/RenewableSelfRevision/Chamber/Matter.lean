import RenewableSelfRevision.Chamber.Jump

/-! Derive the token balance from the actual guard and destination
map. No balance is imposed on the permitted event strings. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}
open Renewal.Material

def tokens (z : State I J) : Holding :=
  ⟨z.active.isSome,z.spare.isSome,z.kit,z.pocket⟩

def material : Event I J O → Renewal.Material.Event
  | .reaction (.copy _) => .copy
  | .reaction (.load _) => .load
  | .reaction (.probe _ _) => .probe
  | .reaction .quench => .quench
  | .reaction (.loss _) | .reaction (.discard _) => .discard
  | .reaction (.promote _) => .promote
  | .reaction .rebuild => .renew
  | .reaction .close => .close
  | .reaction .decay => .decay
  | .reaction .fail => .lose
  | _ => .other

theorem admissible {c : I} (e : Event I J O) (ha : x.active = some c)
    (hg : enabled x e) : admitted (tokens x) (material e) = true := by
  cases e with
  | instruction => simp [admitted,tokens,ha,material]
  | reaction r =>
    cases r <;> simp only [enabled,guard] at hg <;>
      simp_all [admitted,tokens,material]

theorem mapped (p : Price I J O) (s : Step I J O) :
    tokens (out p s) = act (tokens s.src) (material s.e) := by
  obtain ⟨x,c,e⟩ := s
  cases e with
  | instruction => rfl
  | reaction r => cases r <;> rfl

theorem projection (h : Steps C p x w y) :
    legal (tokens x) (w.map (fun r => material r.e)) ∧
    tokens y = finish (tokens x) (w.map (fun r => material r.e)) := by
  induction h with
  | nil => exact ⟨trivial,rfl⟩
  | @cons r _ _ ok _ ih =>
    rw [List.map_cons,legal,finish,← mapped p r]
    exact ⟨⟨admissible r.e ok.token ok.enabledFrom,ih.1⟩,ih.2⟩

theorem gross (h : Steps C p x w y) :
    let l := w.map (fun r => material r.e)
    held (tokens x) + (l.map incoming).sum = held (tokens y) + exports (tokens x) l := by
  obtain ⟨ha,hb⟩ := projection h
  dsimp only
  rw [hb]
  exact history_balance _ _ ha

end RenewableSelfRevision.Chamber
