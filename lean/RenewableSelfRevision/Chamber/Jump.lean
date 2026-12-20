import RenewableSelfRevision.Chamber.System

/-! A resolved transition includes the active constructor at the
moment of payment. Stock guards precede any change of state. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}

def guard (x : State I J) : Label I J → Prop
  | .repair j => 0 < x.damage j
  | .copy _ => x.spare = none ∧ x.kit
  | .load i => x.spare = some i ∧ x.kit ∧ x.pocket = false
  | .probe i _ => x.spare = some i ∧ x.kit ∧ x.pocket
  | .quench => x.pocket
  | .loss i | .discard i => x.spare = some i
  | .promote i => x.spare = some i ∧ x.kit
  | .rebuild => x.kit = false
  | .close | .decay => x.kit
  | _ => True

def enabled (x : State I J) : Event I J O → Prop
  | .reaction r => guard x r
  | .instruction _ _ _ => True

def react (x : State I J) : Label I J → State I J
  | .input | .readout => x
  | .harm j => {x with damage := Function.update x.damage j (x.damage j + 1)}
  | .repair j => {x with damage := Function.update x.damage j (x.damage j - 1)}
  | .copy i => {x with spare := some i}
  | .load _ => {x with pocket := true}
  | .probe i b =>
    {x with pocket := false
            trial := fun j c => if (i,b) = (j,c) then x.trial j c + 1 else x.trial j c}
  | .quench => {x with pocket := false}
  | .loss _ | .discard _ => {x with spare := none, pocket := false}
  | .promote i => {x with active := some i, spare := none, kit := false, pocket := false}
  | .rebuild => {x with kit := true, pocket := false, trial := 0}
  | .close => {x with pocket := false, trial := 0}
  | .decay => {x with kit := false}
  | .fail => {x with active := none}

def edit (x : State I J) : Event I J O → State I J
  | .reaction r => react x r
  | .instruction _ _ _ => x

structure Step (I J O : Type) where
  src : State I J
  c : I
  e : Event I J O

variable (C : Capacity I J) (p : Price I J O) (s : Step I J O)

def out : State I J :=
  {edit s.src s.e with
    work := s.src.work - cost p s.c s.e + input s.e
    occupied := s.src.occupied + slots p s.e}

structure Enabled : Prop where
  initial : Bounded C s.src
  live : Live C s.src
  token : s.src.active = some s.c
  enabledFrom : enabled s.src s.e
  funded : cost p s.c s.e ≤ s.src.work
  fit : Bounded C (out p s)

inductive Steps : State I J → List (Step I J O) → State I J → Prop
  | nil (x : State I J) : Steps x [] x
  | cons {r : Step I J O} {l : List (Step I J O)} {y : State I J}
      (ok : Enabled C p r) (tail : Steps (out p r) l y) : Steps r.src (r::l) y

variable {C p s} {x y : State I J} {w : List (Step I J O)}

theorem Steps.each (h : Steps C p x w y) : ∀ r ∈ w, Enabled C p r := by
  induction h with
  | nil => simp
  | cons ok _ ih => simpa [ok] using ih

theorem Steps.split {v : List (Step I J O)} (h : Steps C p x (w++v) y) :
    ∃ z, Steps C p x w z ∧ Steps C p z v y := by
  induction w generalizing x with
  | nil => exact ⟨x,.nil x,h⟩
  | cons r w ih =>
    cases h with
    | cons h ht =>
      obtain ⟨z,h₁,h₂⟩ := ih ht
      exact ⟨z,.cons h h₁,h₂⟩

theorem Steps.append {v : List (Step I J O)} {z : State I J}
    (h : Steps C p x w y) (ht : Steps C p y v z) : Steps C p x (w++v) z := by
  induction h with
  | nil => exact ht
  | cons ok _ ih => exact .cons ok (ih ht)

theorem Steps.bounded (h : Steps C p x w y) (hx : Bounded C x) : Bounded C y := by
  induction h with
  | nil => exact hx
  | cons ok _ ih => exact ih ok.fit

theorem no_post_failure (h : Steps C p x w y) (hx : ¬ Live C x) : w = [] ∧ x = y := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | cons ok _ => exact absurd ok.live hx

theorem read_after_pay {c : I} (h : Enabled C p ⟨x,c,.reaction .readout⟩) :
    (out p ⟨x,c,.reaction .readout⟩).work + p.read + p.monitor = x.work := by
  have hh := h.funded
  simp only [cost,fee] at hh
  simp only [out,cost,fee,input]
  omega

end RenewableSelfRevision.Chamber
