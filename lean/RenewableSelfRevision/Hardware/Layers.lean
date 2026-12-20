import RenewableSelfRevision.Hardware.Tape

namespace RenewableSelfRevision.Hardware.Tape
open Faces
open scoped Classical
noncomputable section

def encode {X : Type*} (x : X) := fun y : X => decide (x=y)
def logic {X Y : Type*} (f : X → Y) (u : X → Bool) (z : Y) :=
  decide (∃ x, encode x = u ∧ f x = z)

theorem injective {X : Type*} : Function.Injective (encode (X := X)) := by
  intro x y he
  have hh := congrFun he y
  simpa [encode] using hh

theorem signal {X Y : Type*} (f : X → Y) (x : X) : logic f (encode x) = encode (f x) := by
  ext y
  simp [logic,injective.eq_iff]
  rfl

def Built {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (depth : ℕ) :=
  Strip (reach.inputs X)
    ((Formula.all Y).map (fun y x => logic f x y) ++ reach.inputs X) depth ∧
  ∀ x, logic f (encode x) = encode (f x)

theorem built {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) : ∃ n, Built f n := by
  obtain ⟨n,h⟩ := reach.synthesize (logic f)
  exact ⟨n,h,signal f⟩

abbrev Raw (A Q I : Type*) := Word A Q × Bool × Bool × Option I
abbrev Banks (A Q : Type*) := Stage A Q × Option (Stage A Q) × Option (Stage A Q)

variable {A Q I : Type*}

def listen (f : Rule A Q I) (x : Raw A Q I) : Stage A Q :=
  load f x.1 x.2.1 x.2.2.1 x.2.2.2

def latch (x : Banks A Q) : Word A Q := catchHead x.1 x.2.1 x.2.2

/-- Absence is encoded with an extra existence track. A separate
finite translator can supply the one-hot code for the local receiver. -/
def translate {X : Type*} (w : Bool × (X → Bool)) (y : Option X) : Bool :=
  match y with
  | none => inv w.1
  | some x => gate w.1 (w.2 x)

theorem present {X : Type*} (x : X) : translate (true,encode x) = encode (some x) := by
  ext y
  cases y <;> simp [translate,encode]

theorem absent {X : Type*} : translate (false,fun _ : X => false) = encode none := by
  ext y
  cases y <;> simp [translate,encode]

/-- Every length uses the same finite pair of local tables, loaded in
parallel. The intermediate stage has only nearest-neighbour traffic. -/
theorem layers [Fintype A] [Fintype I] [Fintype Q] (f : Rule A Q I) :
    ∃ n₀ n₁, Built (listen f) n₀ ∧ Built (latch (A := A) (Q := Q)) n₁ ∧
    ∀ n p : ℕ, p < n → ∀ (q : Q) (raw : I) (t : ℕ → A),
      let cmd := f q (t p) (before p) (after n p) (if before p then none else some raw)
      let d := shift (before p) (after n p) cmd.2.2
      let g := fun i => listen f (pack t p q i,before i,after n i,if before i then none else some raw)
      target p d < n ∧
      (fun i => latch (g i, if 0 < i then some (g (i-1)) else none,
        if i+1 < n then some (g (i+1)) else none)) =
        pack (Function.update t p cmd.1) (target p d) cmd.2.1 := by
  obtain ⟨n₀,h₀⟩ := built (listen f)
  obtain ⟨n₁,h₁⟩ := built (latch (A := A) (Q := Q))
  refine ⟨n₀,n₁,h₀,h₁,?_⟩
  intro n p hp q raw t
  have he (i : ℕ) : listen f (pack t p q i,before i,after n i,if before i then none else some raw) =
      stage f n raw (pack t p q) i := by
    simp only [listen,stage,load]
    cases before i <;> simp
  simp only [he]
  exact single f hp q raw t

end
end RenewableSelfRevision.Hardware.Tape
