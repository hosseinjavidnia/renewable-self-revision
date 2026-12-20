import RenewableSelfRevision.Perron.Bounded

/-! The source-to-port graph. Each successful edge specifies a partial
one-to-one predecessor map. Unused positions may be fresh empty slots. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law
open scoped Classical
variable {S A V : Type*} [Fintype A]

structure Routes (Q : Law S A) (V : Type*) where
  prev : S → A → V → Option V
  inject : ∀ i a, 0 < Q.p i a → ∀ u v w,
    prev i a v = some u → prev i a w = some u → v = w
  load : S → A → V → ℝ
  nn : ∀ i a v, 0 ≤ load i a v
  use : S → A → V → List ℝ

namespace Routes
variable {Q : Law S A} (R : Routes Q V)

/-- Starting only at a genuine replacement, record remaining stock under
unbounded borrowing and no spill. No initial fill is included. -/
inductive FromSource : S → V → ℝ → Prop
  | birth (i : S) (a : A) (v : V) (hp : 0 < Q.p i a) (hv : R.prev i a v = none) :
      FromSource (Q.dest i a) v (R.load i a v)
  | carry (i : S) (a : A) (u v : V) (x : ℝ)
      (hp : 0 < Q.p i a) (hv : R.prev i a v = some u) (hx : FromSource i u x) :
      FromSource (Q.dest i a) v (x - (R.use i a u).sum)

def replaced (i : S) (v : V) : Prop := ∃ x, R.FromSource i v x

abbrev Inherited (i : S) := {v : V // ¬R.replaced i v}

theorem birth_replaced {i : S} {a : A} {v : V} (hp : 0 < Q.p i a)
    (hv : R.prev i a v = none) : R.replaced (Q.dest i a) v :=
  ⟨_,.birth _ _ _ hp hv⟩

theorem carry_replaced {i : S} {a : A} {u v : V} (hp : 0 < Q.p i a)
    (hv : R.prev i a v = some u) (hu : R.replaced i u) : R.replaced (Q.dest i a) v := by
  obtain ⟨x,hx⟩ := hu
  exact ⟨_,.carry _ _ _ _ _ hp hv hx⟩

theorem inherited_prev {i : S} {a : A} (hp : 0 < Q.p i a)
    (v : R.Inherited (Q.dest i a)) : ∃ u : R.Inherited i, R.prev i a v = some u.val := by
  cases h : R.prev i a v.val with
  | none => exact (v.property (R.birth_replaced hp h)).elim
  | some u =>
    exact ⟨⟨u,fun hu => v.property (R.carry_replaced hp h hu)⟩,rfl⟩

def prevPort {i : S} {a : A} (hp : 0 < Q.p i a) :
    R.Inherited (Q.dest i a) → R.Inherited i :=
  fun v => Classical.choose (R.inherited_prev hp v)

theorem prevPort_spec {i : S} {a : A} (hp : 0 < Q.p i a)
    (v : R.Inherited (Q.dest i a)) : R.prev i a v = some (R.prevPort hp v).val :=
  Classical.choose_spec (R.inherited_prev hp v)

theorem prev_inj {i : S} {a : A} (hp : 0 < Q.p i a) :
    Function.Injective (R.prevPort hp) := by
  intro v w h
  have he := R.prevPort_spec hp v
  rw [h] at he
  exact Subtype.ext (R.inject i a hp _ _ _ he (R.prevPort_spec hp w))

variable [Fintype V]

theorem inherited_mono (i j : S) :
    Fintype.card (R.Inherited j) ≤ Fintype.card (R.Inherited i) := by
  induction Q.reach i j with
  | refl => exact le_rfl
  | @tail x y _ hop ih =>
    obtain ⟨a,ha,rfl⟩ := hop
    exact (Fintype.card_le_of_injective _ (R.prev_inj ha)).trans ih

theorem card_eq (i j : S) : Fintype.card (R.Inherited j) = Fintype.card (R.Inherited i) :=
  le_antisymm (R.inherited_mono i j) (R.inherited_mono j i)

def back {i : S} {a : A} (hp : 0 < Q.p i a) :
    R.Inherited (Q.dest i a) ≃ R.Inherited i :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨R.prev_inj hp,R.card_eq _ _⟩)

theorem carried {i : S} {a : A} (hp : 0 < Q.p i a) (u : R.Inherited i) :
    R.prev i a ((R.back hp).symm u).val = some u.val := by
  have h : R.prev i a ((R.back hp).symm u).val =
      some (R.back hp ((R.back hp).symm u)).val := R.prevPort_spec hp _
  rwa [Equiv.apply_symm_apply] at h

theorem replaced_prev {i : S} {a : A} {u v : V} (hp : 0 < Q.p i a)
    (hv : R.prev i a v = some u) (hr : R.replaced (Q.dest i a) v) : R.replaced i u := by
  by_contra hu
  let w : R.Inherited i := ⟨u,hu⟩
  have he : v = ((R.back hp).symm w).val := R.inject i a hp _ _ _ hv (R.carried hp w)
  rw [he] at hr
  exact ((R.back hp).symm w).property hr

end Routes
end RenewableSelfRevision.Transport
