import RenewableSelfRevision.Response.Packets

namespace RenewableSelfRevision.Response.Ledger
open scoped Classical

structure Tray where
  z : Occupied
  work : ℤ
  slots : ℤ
  failed : Bool

structure Order where
  a : Act
  fuel : ℤ
  physical : ℤ
  learn : ℤ
  control : ℤ
  resize : ℤ

/-- false is the host, true is the coupon. -/
abbrev State := Bool → Tray
abbrev Input := Bool → Order
abbrev Frame := State × Input

def apply (x : Tray) (e : Order) : Tray :=
  ⟨step x.z e.a,
    if e.a = .dispose then 0 else x.work+e.fuel-e.physical-e.learn-e.control,
    if e.a = .dispose then 0 else x.slots+e.resize,
    if e.a = .dispose then false else if e.a = .loss then true else x.failed⟩

def advance (x : State) (e : Input) : State := fun i => apply (x i) (e i)

def cap (W M : ℤ) (x : Tray) :=
  0 ≤ x.work ∧ x.work ≤ W ∧ 0 ≤ x.slots ∧ x.slots ≤ M

structure Guards (W : ℤ) (M : Bool → ℤ) (x : State) (e : Input) : Prop where
  materialOK : ∀ i, ready (x i).z (e i).a
  targetOK : ordinary (e false).a
  costOK : ∀ i, 0 ≤ (e i).physical ∧ 0 ≤ (e i).learn ∧ 0 ≤ (e i).control
  costPaid : ∀ i, (e i).physical+(e i).learn+(e i).control ≤ (x i).work
  fuelOK : ∀ i, (e i).fuel = 0 ∨ ((e i).fuel = 1 ∧ (x i).work < W)
  capacity : ∀ i, cap W (M i) (advance x e i)
  failed : (x true).failed = true → (e true).a = .none ∨ (e true).a = .dispose
  engaged : (x true).z.shell = 0 → (e true).a = .none ∨ (e true).a = .spawn
  inactive : (x true).z.shell = 0 ∨ (x true).failed = true →
    (e true).fuel = 0 ∧ (e true).physical = 0 ∧ (e true).learn = 0 ∧
    (e true).control = 0 ∧ (e true).resize = 0
  preparation : (e true).a = .spawn ∨ (e true).a = .copy ∨ (e true).a = .prepare →
    (x false).z.active = 1 ∧ 0 < (e false).physical
  disposal : (e true).a = .dispose →
    (e true).fuel = 0 ∧ (e true).physical = 0 ∧ (e true).learn = 0 ∧
    (e true).control = 0 ∧ (e true).resize = 0 ∧ 0 < (e false).physical

inductive Run (W : ℤ) (M : Bool → ℤ) : State → List Frame → State → Prop
  | start {x : State} (h : ∀ i, cap W (M i) (x i)) : Run W M x [] x
  | more {x y : State} {e : Input} {l : List Frame} (h : Guards W M x e)
      (hs : Run W M (advance x e) l y) : Run W M x ((x,e)::l) y

variable {W : ℤ} {M : Bool → ℤ} {x y : State} {l : List Frame}

def sum (l : List Frame) (f : State → Input → ℤ) := (l.map (Function.uncurry f)).sum

theorem sum_cons (f : State → Input → ℤ) (e : Input) :
    sum ((x,e)::l) f = f x e + sum l f := by simp [sum]

theorem Run.bounds (h : Run W M x l y) : ∀ i, cap W (M i) (y i) := by
  induction h with
  | start h => exact h
  | more _ _ ih => exact ih

theorem Run.work (h : Run W M x l y) (i : Bool) :
    (y i).work = (x i).work + sum l (fun _ e => (e i).fuel)
      - sum l (fun _ e => (e i).physical) - sum l (fun _ e => (e i).learn)
      - sum l (fun _ e => (e i).control) - sum l (fun u e => drop (e i).a (u i).work) := by
  induction h with
  | start => simp [sum]
  | @more x y e l h _ ih =>
    rw [ih]
    simp only [sum_cons,advance,apply,drop]
    split
    · rename_i he
      cases i with
      | false => exact (h.targetOK.2.2.2 he).elim
      | true =>
        obtain ⟨ha,hb,hc,hd,_,_⟩ := h.disposal he
        simp [ha,hb,hc,hd]
        ring
    ring

theorem Run.memory (h : Run W M x l y) (i : Bool) :
    (y i).slots = (x i).slots + sum l (fun _ e => (e i).resize)
      - sum l (fun u e => drop (e i).a (u i).slots) := by
  induction h with
  | start => simp [sum]
  | @more x y e l h _ ih =>
    rw [ih]
    simp only [sum_cons,advance,apply,drop]
    split
    · rename_i he
      cases i with
      | false => exact (h.targetOK.2.2.2 he).elim
      | true =>
        obtain ⟨_,_,_,_,he',_⟩ := h.disposal he
        rw [he']
        ring
    ring

theorem Run.scalar (h : Run W M x l y) (i : Bool) :
    packets (y i).z = packets (x i).z + sum l (fun _ e => imports (e i).a)
      - sum l (fun u e => exports (u i).z (e i).a) := by
  induction h with
  | start => simp [sum]
  | @more x y e l h _ ih =>
    rw [ih]
    simp only [sum_cons,advance,apply,Ledger.scalar (h.materialOK i)]
    ring

theorem Run.compartments (h : Run W M x l y) :
    packets (y false).z + packets (y true).z =
      packets (x false).z + packets (x true).z +
      sum l (fun _ e => imports (e false).a) + sum l (fun _ e => imports (e true).a)
      - sum l (fun u e => exports (u false).z (e false).a)
      - sum l (fun u e => exports (u true).z (e true).a) := by
  rw [h.scalar false,h.scalar true]
  ring

def N (l : List Frame) (i : Bool) (a : Act) :=
  sum l (fun _ e => tick (e i).a a)

def removed (l : List Frame) (i : Bool) (f : Occupied → ℤ) :=
  sum l (fun x e => drop (e i).a (f (x i).z))

theorem Run.coordinate (h : Run W M x l y) (i : Bool) :
    (y i).z = ⟨
      (x i).z.shell + N l i .spawn - removed l i Occupied.shell,
      (x i).z.active + N l i .copy - N l i .loss - removed l i Occupied.active,
      (x i).z.stock + N l i .prepare - removed l i Occupied.stock,
      (x i).z.spare + N l i .build - N l i .lost - N l i .discard -
        N l i .promote - removed l i Occupied.spare,
      (x i).z.app + N l i .renew - N l i .promote - N l i .decay - removed l i Occupied.app,
      (x i).z.pocket + N l i .load - sum l (fun u e => pocketOut (u i).z (e i).a)
        - removed l i Occupied.pocket⟩ := by
  induction h with
  | start => simp [N,removed,sum]
  | @more x y e l h _ ih =>
    rw [ih]
    simp only [advance,apply,material (h.materialOK i),bill,N,removed,sum_cons,
      Occupied.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

end RenewableSelfRevision.Response.Ledger

