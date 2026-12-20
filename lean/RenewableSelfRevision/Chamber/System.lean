import RenewableSelfRevision.Renewal.Material
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Real.Basic

/-! States and channels of the compartment, before exposure to an
environment. I labels constructor types, J damage coordinates, O paid
nonreaction instructions. The current effective rates are evaluated
after fixing a regime and a controller state. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}

structure State (I J : Type) where
  active : Option I
  spare : Option I
  kit : Bool
  pocket : Bool
  work : ℕ
  damage : J → ℕ
  trial : I → Bool → ℕ
  occupied : ℤ

structure Capacity (I J : Type) where
  work : ℕ
  memory : ℕ
  damage : J → ℕ
  counter : I → Bool → ℕ
  vital : Set J

def Bounded (C : Capacity I J) (x : State I J) :=
  x.work ≤ C.work ∧ (∀ j, x.damage j ≤ C.damage j) ∧
  (∀ i b, x.trial i b ≤ C.counter i b) ∧ 0 ≤ x.occupied ∧ x.occupied ≤ C.memory

def Live (C : Capacity I J) (x : State I J) :=
  x.active.isSome = true ∧ ∀ j ∈ C.vital, x.damage j < C.damage j

abbrev Config (C : Capacity I J) := {x : State I J // Bounded C x}

abbrev Code (C : Capacity I J) :=
  Option I × Option I × Bool × Bool × Fin (C.work+1) ×
    (∀ j, Fin (C.damage j+1)) × (∀ i b, Fin (C.counter i b+1)) × Fin (C.memory+1)

def encode {C : Capacity I J} (x : Config C) : Code C :=
  (x.val.active,x.val.spare,x.val.kit,x.val.pocket,
    ⟨x.val.work,Nat.lt_succ_of_le x.property.1⟩,
    fun j => ⟨x.val.damage j,Nat.lt_succ_of_le (x.property.2.1 j)⟩,
    fun i b => ⟨x.val.trial i b,Nat.lt_succ_of_le (x.property.2.2.1 i b)⟩,
    ⟨x.val.occupied.toNat,by have := x.property.2.2.2; omega⟩)

def decode {C : Capacity I J} (c : Code C) : State I J :=
  ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,
    fun j => c.2.2.2.2.2.1 j,fun i b => c.2.2.2.2.2.2.1 i b,c.2.2.2.2.2.2.2⟩

theorem decoded {C : Capacity I J} (x : Config C) : decode (encode x) = x.val := by
  simp only [decode,encode,Int.toNat_of_nonneg x.property.2.2.2.1]

instance [Fintype I] [Fintype J] (C : Capacity I J) : Fintype (Config C) :=
  Fintype.ofInjective encode fun x y h => Subtype.ext
    ((decoded x).symm.trans ((congrArg decode h).trans (decoded y)))

inductive Label (I J : Type) where
  | input | harm (j : J) | repair (j : J) | copy (i : I) | load (i : I)
  | probe (i : I) (b : Bool) | quench | loss (i : I) | discard (i : I)
  | promote (i : I) | rebuild | close | decay | fail | readout
  deriving Fintype

inductive Command where
  | wait | build | load | test | quench | discard | promote
  | rebuild | close | sense | learn
  deriving Fintype

inductive Kind where
  | learn | control
  deriving Fintype

inductive Event (I J O : Type) where
  | reaction (r : Label I J)
  | instruction (tag : Kind) (order : ℕ) (o : O)

structure Price (I J O : Type) where
  repair : J → I → ℕ
  build : I → ℕ
  probe : I → ℕ
  load : ℕ
  quench : ℕ
  discard : ℕ
  promote : I → ℕ
  rebuild : ℕ
  erase : ℕ
  read : ℕ
  monitor : ℕ
  debit : O → ℕ
  slots : O → ℤ

structure Charged (p : Price I J O) : Prop where
  erase : 0 < p.erase
  load : 0 < p.load
  quench : 0 < p.quench
  discard : 0 < p.discard
  read : 0 < p.read
  monitor : 0 < p.monitor
  debit : ∀ o, 0 < p.debit o

def fee (p : Price I J O) (c : I) : Label I J → ℕ
  | .repair j => p.repair j c
  | .copy _ => p.build c
  | .load _ => p.load
  | .probe i _ => p.probe i
  | .quench => p.quench
  | .discard _ => p.discard
  | .promote i => p.promote i
  | .rebuild => p.rebuild + p.erase
  | .close => p.erase
  | .readout => p.read + p.monitor
  | _ => 0

def cost (p : Price I J O) (c : I) : Event I J O → ℕ
  | .reaction r => fee p c r
  | .instruction _ _ o => p.debit o

def input : Event I J O → ℕ
  | .reaction .input => 1
  | _ => 0

def slots (p : Price I J O) : Event I J O → ℤ
  | .instruction _ _ o => p.slots o
  | _ => 0

end RenewableSelfRevision.Chamber
