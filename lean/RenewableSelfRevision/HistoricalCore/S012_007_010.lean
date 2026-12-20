import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-! S12.7–10, H04. Reachability is existential *separately* for every
diagnostic and every required environmental transition. No exchange of
quantifiers with a common policy under partial observation. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore
open Set
open scoped Classical

structure Test (S A : Type*) where
  eligible : Set S
  ask : S → A → Prop
  step : S → A → S → Prop

namespace Test
variable {S A : Type*} (D : Test S A)

def pre (W : Set S) := {x | x ∈ D.eligible ∧ ∀ a, D.ask x a → ∃ y ∈ W, D.step x a y}
def feasible (C : Set S) := C ⊆ D.pre C

theorem mono : Monotone D.pre := by
  intro X Y h x hx
  refine ⟨hx.1,fun a ha => ?_⟩
  obtain ⟨y,hy,hs⟩ := hx.2 a ha
  exact ⟨y,h hy,hs⟩

def stage : ℕ → Set S
  | 0 => D.eligible
  | n+1 => D.pre (stage n)

theorem decreasing : Antitone D.stage := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact fun _ h => h.1
  | succ n ih => exact D.mono ih

theorem retains {C : Set S} (hc : D.feasible C) (n : ℕ) : C ⊆ D.stage n := by
  induction n with
  | zero => exact fun _ h => (hc h).1
  | succ n ih => exact hc.trans (D.mono ih)

section Finite
variable [Fintype S]

def core := D.stage D.eligible.toFinset.card

theorem stable {d : ℕ → Set S} {F : Set S → Set S}
    (hstep : ∀ i, d (i+1) = F (d i)) (hd : Antitone d) :
    F (d (d 0).toFinset.card) = d (d 0).toFinset.card := by
  let m := (d 0).toFinset.card
  have bound (n : ℕ) (h : d (n+1) ≠ d n) :
      (d (n+1)).toFinset.card + n < m := by
    have drop (n : ℕ) (e : d (n+1) ≠ d n) :
        (d (n+1)).toFinset.card < (d n).toFinset.card :=
      Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
        (Set.ssubset_iff_subset_ne.mpr ⟨hd (Nat.le_succ n),e⟩))
    induction n with
    | zero => exact drop 0 h
    | succ n ih =>
      have h' := ih (fun e => h (by rw [hstep (n+1),e,← hstep n]; exact e))
      have ht := drop (n+1) h
      omega
  rw [← hstep]
  by_contra hb
  have := bound m hb
  omega

theorem fixed : D.pre D.core = D.core :=
  stable (F:=D.pre) (fun _ => rfl) D.decreasing

theorem works : D.feasible D.core := D.fixed.ge

theorem greatest {x : S} : x ∈ D.core ↔ ∃ C, x ∈ C ∧ D.feasible C :=
  ⟨fun h => ⟨D.core,h,D.works⟩,fun ⟨_,h,hc⟩ => D.retains hc _ h⟩

theorem restart (R : S → Prop) :
    (∃ x ∈ D.core, R x) ↔ ∃ C, D.feasible C ∧ ∃ x ∈ C, R x := by
  constructor
  · exact fun h => ⟨_,D.works,h⟩
  rintro ⟨C,hC,x,hx,hr⟩
  exact ⟨_,D.retains hC _ hx,hr⟩

theorem nesting (E : Test S A) (he : D.eligible ⊆ E.eligible)
    (ha : ∀ x a, x ∈ D.eligible → E.ask x a → D.ask x a)
    (hs : ∀ x a y, D.step x a y → E.step x a y) :
    D.core ⊆ E.core := by
  apply E.retains (C:=D.core) _ _
  intro x hx
  obtain ⟨h,hh⟩ := D.works hx
  refine ⟨he h,fun a hq => ?_⟩
  obtain ⟨y,hy,hr⟩ := hh a (ha x a h hq)
  exact ⟨y,hy,hs _ _ _ hr⟩

end Finite

inductive Walk (C : Set S) : S → List A → S → Prop
  | nil {x} : x ∈ C → Walk C x [] x
  | cons {x y z a w} : x ∈ C → D.ask x a → D.step x a y → Walk C y w z →
      Walk C x (a::w) z

variable {Z : Type*}

/-- Regime names can include the phase of a protected interval. Local
diagnostic and perturbation inputs remain separate in the same machine. -/
structure Scope (Z : Type*) where
  tag : S → Z
  edge : Z → A → Z → Prop
  request : ∀ x a z, x ∈ D.eligible → edge (tag x) a z → D.ask x a
  result : ∀ x a z y, x ∈ D.eligible → edge (tag x) a z → D.step x a y → tag y = z

namespace Scope
variable {D} (G : D.Scope Z)

inductive Word : Z → List A → Z → Prop
  | nil {z} : Word z [] z
  | cons {z r u a w} : G.edge z a r → Word r w u → Word z (a::w) u

theorem follows {C : Set S} (hc : D.feasible C) {x : S} (hx : x ∈ C)
    {w : List A} {z : Z} (hw : G.Word (G.tag x) w z) :
    ∃ y ∈ C, G.tag y = z ∧ D.Walk C x w y := by
  generalize he : G.tag x = r at hw
  induction hw generalizing x with
  | nil => exact ⟨x,hx,he,.nil hx⟩
  | cons h _ ih =>
    rw [← he] at h
    obtain ⟨hel,ret⟩ := hc hx
    have hr := G.request _ _ _ hel h
    obtain ⟨y,hy,hs⟩ := ret _ hr
    obtain ⟨z,hz,hg,hz'⟩ := ih hy (G.result _ _ _ _ hel h hs)
    exact ⟨z,hz,hg,.cons hx hr hs hz'⟩

def reaches (x : S) := ∀ z, ∃ w, G.Word (G.tag x) w z

theorem covers {C : Set S} (hc : D.feasible C) {x : S} (hx : x ∈ C) (hr : G.reaches x) :
    ∀ z, ∃ y ∈ C, G.tag y = z := by
  intro z
  obtain ⟨w,hw⟩ := hr z
  obtain ⟨y,hy,hg,_⟩ := G.follows hc hx hw
  exact ⟨y,hy,hg⟩

theorem criterion [Fintype S] (x : S) (hr : G.reaches x) :
    x ∈ D.core ↔
      ∃ C, x ∈ C ∧ D.feasible C ∧ ∀ z, ∃ y ∈ C, G.tag y = z := by
  rw [D.greatest]
  exact ⟨fun ⟨C,hx,hc⟩ => ⟨C,hx,hc,G.covers hc hx hr⟩,
    fun ⟨C,hx,hc,_⟩ => ⟨C,hx,hc⟩⟩

theorem cannot {x : S} {w : List A} {z : Z} (hw : G.Word (G.tag x) w z)
    (he : ∀ y ∈ D.eligible, G.tag y ≠ z) : ¬∃ C, x ∈ C ∧ D.feasible C := by
  rintro ⟨C,hx,hc⟩
  obtain ⟨y,hy,hg,_⟩ := G.follows hc hx hw
  exact he y (hc hy).1 hg

end Scope
end Test
end RenewableSelfRevision.HistoricalCore
