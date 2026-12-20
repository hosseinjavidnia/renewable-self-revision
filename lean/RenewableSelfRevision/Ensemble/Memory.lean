import RenewableSelfRevision.Ensemble.Tree
import RenewableSelfRevision.Matched.Observation

open Finset Matrix
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Problem

variable {S H A O I : Type*} (P : Problem S H A O) (key : H → I)

def read (T : I → A) : (n : ℕ) → H → Tree A O n
  | 0,_ => .leaf
  | n+1,h => .node (T (key h)) (fun o => read T n (P.next h (T (key h)) o))

def branches {n : ℕ} (h : H) (t : Tree A O n) (k : I) (b : A) : Prop :=
  match t with
  | .leaf => False
  | .node a d => (key h = k ∧ a = b) ∨ ∃ o, branches (P.next h a o) (d o) k b

def shared {n : ℕ} (h : H) (t : Tree A O n) :=
  ∀ k a b, P.branches key h t k a → P.branches key h t k b → a = b

theorem implements {n : ℕ} (T : I → A) (h : H) (t : Tree A O n) :
    t = P.read key T n h ↔ ∀ k b, P.branches key h t k b → b = T k := by
  induction t generalizing h with
  | leaf => simp [read,branches]
  | @node n a d ih =>
    rw [read,Tree.node.injEq]
    constructor
    · rintro ⟨rfl,hf⟩ k b hb
      rcases hb with ⟨rfl,rfl⟩|⟨o,ho⟩
      · rfl
      exact (ih o _).mp (congrFun hf o) _ _ ho
    intro ht
    have hh := ht (key h) a (.inl ⟨rfl,rfl⟩)
    refine ⟨hh,funext fun o => ?_⟩
    rw [←hh]
    exact (ih o _).mpr fun k b hb => ht k b (.inr ⟨o,hb⟩)

theorem compile [Nonempty A] {n : ℕ} (h : H) (t : Tree A O n) :
    P.shared key h t ↔ ∃ T, t = P.read key T n h := by
  constructor
  · intro hs
    let T (k : I) := if he : ∃ a, P.branches key h t k a then he.choose else Classical.arbitrary A
    refine ⟨T,(P.implements key T h t).mpr fun k b hkb => ?_⟩
    have he : ∃ a, P.branches key h t k a := ⟨b,hkb⟩
    rw [show T k = _ from dif_pos he]
    exact hs _ _ _ hkb he.choose_spec
  rintro ⟨T,hT⟩ k a b ha hb
  have he := (P.implements key T h t).mp hT
  exact (he _ _ ha).trans (he _ _ hb).symm

variable [Fintype S] [Fintype O] [Fintype I] [Fintype A]

def scores (legal : (I → A) → Prop) (n : ℕ) (h : H) (σ : S → ℝ) :=
  (univ.filter legal).image fun T => P.score (P.read key T n h) h σ

theorem attainable (legal : (I → A) → Prop) (n : ℕ) (h : H) (σ : S → ℝ) (z : ℝ) :
    z ∈ P.scores key legal n h σ ↔ ∃ t : Tree A O n,
      P.score t h σ = z ∧ ∃ T, legal T ∧ ∀ k b, P.branches key h t k b → b = T k := by
  rw [scores,mem_image]
  constructor
  · rintro ⟨T,hT,rfl⟩
    exact ⟨_,rfl,T,(mem_filter.mp hT).2,(P.implements key T h _).mp rfl⟩
  rintro ⟨t,ht,T,hT,hb⟩
  rw [(P.implements key T h t).mpr hb] at ht
  exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩,ht⟩

theorem exact_relaxation [Nonempty A] (legal : (I → A) → Prop)
    (n : ℕ) (h : H) (σ : S → ℝ) :
    (∀ z ∈ P.scores key legal n h σ, z ≤ P.best n h σ) ∧
    (P.best n h σ ∈ P.scores key legal n h σ ↔
      ∃ T, legal T ∧ P.regret (P.read key T n h) h σ = 0) := by
  constructor
  · intro z hz
    obtain ⟨T,_,rfl⟩ := mem_image.mp hz
    linarith [(P.telescoping (P.read key T n h) h σ).1,(P.telescoping (P.read key T n h) h σ).2]
  simp [scores,fun T => (P.telescoping (P.read key T n h) h σ).2,sub_eq_zero]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

end RenewableSelfRevision.Ensemble.Problem
