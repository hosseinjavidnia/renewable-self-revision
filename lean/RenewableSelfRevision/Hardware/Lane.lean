import RenewableSelfRevision.Hardware.Growth
import RenewableSelfRevision.Hardware.Strain

open Set Real
noncomputable section
namespace RenewableSelfRevision.Hardware.Lane

/-- Single conducting end, with or without the one adjacent staging
clamp. Controlled ports can disable (only) the direct compression route. -/
structure Site where
  width : ℕ
  neighbour : Bool
  direct : Bool
  constructor : Bool

structure Word where
  serial : ℕ
  marks : List Bool
  deriving DecidableEq

def Word.tip (w : Word) : Option Bool := w.marks.getLast?

inductive Charge | dry | loaded | strained deriving DecidableEq

/-- The state exists only after charge and while the wall stays sealed.
The support remains engaged until shear. 'loose' stores each actual
attachment in order. Separate state for the one-shot service stimulus. -/
structure Bay where
  front : Word
  rear : Option Word := none
  links : ℕ := 0
  loose : List Bool := []
  packet : Charge := .dry
  live : Bool := false
  impulse : Bool := false
  deriving DecidableEq

inductive Act
  | link | add (b : Bool) | press (i : ℕ) | catchRear (i : ℕ)
  | fuel | convert | expire | shear | slip
  | stimulate | wall | draw | cut
  deriving DecidableEq

open Act

/-- An outcome track of the elementary pulses. A failed guard has
no successful continuation through that operation. Higher-level
fallbacks must use their own operations (expiry, shear, etc.). -/
def act (p : Site) (s : Bay) : Act → Option Bay
  | link => if !s.live && !s.impulse && p.constructor && s.links < 2 && s.rear.isNone then
      some {s with links := s.links+1} else none
  | add b => if !s.live && !s.impulse && s.links == 2 && s.loose.length < p.width && s.rear.isNone then
      some {s with loose := s.loose ++ [b]} else none
  | press i => if !s.live && !s.impulse && p.direct && s.links == 2 && s.loose.length == p.width && s.rear.isNone then
      some {s with front := ⟨i,s.loose⟩, links := 0, loose := []} else none
  | catchRear i => if !s.live && !s.impulse && p.neighbour && s.links == 2 && s.loose.length == p.width &&
        s.rear.isNone then
      some {s with rear := some ⟨i,s.loose⟩, loose := []} else none
  | fuel => if s.rear.isSome && s.packet == .dry then
      some {s with packet := .loaded} else none
  | convert => if s.packet == .loaded then some {s with packet := .strained} else none
  | expire => if s.packet != .dry then some {s with packet := .dry} else none
  | shear => some {s with links := 0, loose := [], rear := none, packet := .dry}
  | slip => match s.rear, s.packet with
      | some w, .strained => some {s with front := w, rear := none, packet := .dry, links := 0}
      | _,_ => none
  | stimulate => if !s.live && !s.impulse && s.rear.isNone && s.loose.isEmpty && s.packet == .dry then some {s with live := true} else none
  | .wall => if s.live then some {s with live := false, impulse := true} else none
  | draw => if s.impulse then some {s with impulse := false} else none
  | cut => none

def run (p : Site) (s : Bay) : List Act → Option Bay
  | [] => some s
  | a :: xs => (act p s a).bind fun u => run p u xs

theorem append (p : Site) (s : Bay) (a b : List Act) :
    run p s (a++b) = (run p s a).bind (fun u => run p u b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,run,run,Option.bind_assoc]
    simp only [ih]

def bare (w : Word) : Bay := {front := w}
def ready (w : Word) : Bay := {front := w,links := 2}
def heldPair (w u : Word) (q : Charge) : Bay := {front := w,links := 2,rear := some u,packet := q}
def links := [link,link]
def pay := [stimulate,Act.wall,draw]
def feed (u : Word) := u.marks.map Act.add
def stage (u : Word) := feed u ++ [catchRear u.serial]
def replace (u : Word) := feed u ++ [press u.serial]
def assess (u : Word) := stage u ++ [fuel,convert]
def shift (u : Word) := assess u ++ (slip :: (pay ++ links))

variable {p : Site} (w u : Word)

theorem position (s : Bay) (h : s.links = 2) (hr : s.rear = none)
    (hv : s.live = false) (hi : s.impulse = false) (l : List Bool)
    (hl : s.loose.length + l.length ≤ p.width) :
    run p s (l.map Act.add) = some {s with loose := s.loose ++ l} := by
  induction l generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    rw [List.length_cons] at hl
    simp only [List.map_cons, run, act, h, hr, hv, hi, Bool.not_false, decide_eq_true_eq.mpr
      (show s.loose.length < p.width by omega)]
    simp only [beq_self_eq_true,Option.isNone_none,Bool.and_self,if_true,Option.bind_some]
    rw [ih {s with links := 2,rear := none,loose := s.loose ++ [x],live := false,impulse := false} rfl rfl rfl rfl (by simp;omega)]
    simp

theorem impossible (p : Site) (s : Bay) (a : List Act) :
    run p s (cut :: a) = none ∧ (s.impulse = false → run p s (draw :: a) = none) ∧
    (p.constructor = false → run p s (link :: a) = none) ∧
    (p.direct = false → ∀ i, run p s (press i :: a) = none) ∧
    (p.neighbour = false → ∀ i, run p s (catchRear i :: a) = none) := by
  simp [run,act];grind

theorem exposed (hu : u.marks.length = p.width) (hn : p.neighbour = true) :
    run p (ready w) (stage u) = some (heldPair w u .dry) ∧
    run p (ready w) (assess u) = some (heldPair w u .strained) := by
  have he : run p (ready w) (stage u) = some (heldPair w u .dry) := by
    rw [stage,feed,append,position _ rfl rfl rfl rfl _ (by simp [ready,hu])]
    simp [run,act,ready,heldPair,hu,hn]
  exact ⟨he,by rw [assess,append,he]; rfl⟩

theorem direct (hu : u.marks.length = p.width) (hd : p.direct = true) :
    run p (ready w) (replace u) = some (bare u) := by
  rw [replace,feed,append,position _ rfl rfl rfl rfl _ (by simp [ready,hu])]
  simp [run,act,ready,bare,hu,hd]

end RenewableSelfRevision.Hardware.Lane

namespace RenewableSelfRevision.Hardware.Lane
open Act
variable {p : Site} (w u : Word)

/-- With no neighbouring clamp, no number of attempts on this wall
creates a clamped spare or promotes one. -/
theorem single (hn : p.neighbour = false) (s t : Bay) (a : List Act)
    (hs : s.rear = none) (h : run p s a = some t) : t.rear = none ∧ slip ∉ a := by
  induction a generalizing s with
  | nil => simp only [run,Option.some.injEq] at h; simp [←h,hs]
  | cons x a ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,ht⟩ := h
    have hm : v.rear = none ∧ slip ≠ x := by
      cases x <;> simp [act,hn,hs] at hv <;> grind
    exact ⟨(ih v hm.1 ht).1, by simp [hm.2,(ih v hm.1 ht).2]⟩

/-- Withdrawal and exhaustion checks at the actual tested configuration. -/
theorem cuts (p : Site) :
    run p (heldPair w u .strained) (cut :: pay) = none ∧
    run p (heldPair w u .strained) (shear :: pay) = some (bare w) ∧
    run p (heldPair w u .dry) [slip] = none ∧
    run p (heldPair w u .loaded) [slip] = none ∧
    run p (heldPair w u .strained) [convert] = none ∧
    run p (heldPair w u .strained) [expire,slip] = none ∧
    run p (heldPair w u .strained) [slip,cut] = none ∧
    run p (heldPair w u .strained) (slip :: pay) = some (bare u) ∧
    run {p with constructor := false} (heldPair w u .strained) (slip :: (pay ++ links)) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem service_guard (p : Site) (s : Bay) :
    act p s draw ≠ none → s.impulse = true := by simp [act]

theorem no_prepayment (p : Site) (s : Bay) (hs : s.live = true ∨ s.impulse = true)
    (hr : s.rear = none) (a : Act) (t : Bay) (ht : act p s a = some t) :
    t.front = s.front ∧ t.rear = none ∧ (a = draw ∨ t.live = true ∨ t.impulse = true) := by
  cases a <;> simp [act,hr] at ht <;> grind

theorem growth (hp : p.constructor = true) :
    run p (bare w) links = some (ready w) ∧
    run p (bare w) (pay ++ links) = some (ready w) ∧
    run p (bare w) (links ++ pay) = some (ready w) := by
  cases p; simp at hp;subst hp;exact ⟨rfl,rfl,rfl⟩

theorem turnover (hp : p.constructor = true) (hu : u.marks.length = p.width)
    (hn : p.neighbour = true) :
    run p (ready w) (shift u) = some (ready u) ∧
    run p (ready w) (assess u ++ (shear :: (links ++ pay))) = some (ready w) := by
  rw [shift,append,append p _ (assess u), (exposed w u hu hn).2]
  exact ⟨(growth u hp).2.1,(growth w hp).2.2⟩

theorem basal (hp : p.constructor = true) (hu : u.marks.length = p.width)
    (hd : p.direct = true) :
    run p (bare w) (links ++ replace u ++ (pay ++ links)) = some (ready u) := by
  rw [append,append,(growth w hp).1,Option.bind_some,direct w u hu hd,Option.bind_some]
  exact (growth u hp).2.1

def marked (a : List Bool) (b : Bool) (i : ℕ) : Word := ⟨i,a++[b]⟩

theorem both (hp : p.constructor = true) (hn : p.neighbour = true) (hd : p.direct = true)
    (a : List Bool) (hw : a.length+1 = p.width) (b : Bool) :
    let first := marked a b 0
    let copy := marked a b 1
    let opp := marked a (!b) 2
    let back := marked a b 3
    let base := links ++ replace copy ++ (pay ++ links)
    copy.marks = first.marks ∧ copy ≠ first ∧ copy.tip ≠ opp.tip ∧
    back.tip = copy.tip ∧ back ≠ copy ∧
    run p (bare first) base = some (ready copy) ∧
    run p (bare first) (base ++ shift opp) = some (ready opp) ∧
    run p (bare first) ((base ++ shift opp) ++ shift back) = some (ready back) := by
  intro first copy opp back base
  have he (v i) : (marked a v i).marks.length = p.width := by simp [marked,hw]
  have h₀ := basal first copy hp (he _ _) hd
  have h₁ : run p (bare first) (base ++ shift opp) = some (ready opp) := by
    rw [append,h₀];exact (turnover copy opp hp (he _ _) hn).1
  refine ⟨rfl,by simp [first,copy,marked],?_,rfl,by simp [back,copy,marked],h₀,h₁,?_⟩
  · cases b <;> simp [copy,opp,Word.tip,marked]
  rw [append,h₁];exact (turnover opp back hp (he _ _) hn).1

end RenewableSelfRevision.Hardware.Lane
