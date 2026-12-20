import RenewableSelfRevision.Hardware.Records
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Max

open Finset Matrix
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

inductive Tree (A O : Type*) : ℕ → Type _
  | leaf : Tree A O 0
  | node {n : ℕ} (a : A) (sub : O → Tree A O n) : Tree A O (n+1)

/-- The hidden states include resource, latch, path-event automata and
failure flags. Input to next is the public state, issued command and
external receipt only. Illegal attempts keep their actual outcome law. -/
structure Problem (S H A O : Type*) where
  next : H → A → O → H
  K : H → A → O → Matrix S S ℝ
  price : H → A → S → ℝ
  finish : H → S → ℝ

namespace Problem
variable {S H A O : Type*} [Fintype S] [Fintype O] [Fintype A] [Nonempty A]
    (P : Problem S H A O)

def score {n : ℕ} (t : Tree A O n) (h : H) (σ : S → ℝ) : ℝ :=
  match t with
  | .leaf => σ ⬝ᵥ P.finish h
  | .node a d => σ ⬝ᵥ P.price h a +
    ∑ o, score (d o) (P.next h a o) (σ ᵥ* P.K h a o)

def best : ℕ → H → (S → ℝ) → ℝ
  | 0,h,σ => σ ⬝ᵥ P.finish h
  | n+1,h,σ => univ.sup' univ_nonempty fun a =>
      σ ⬝ᵥ P.price h a +
        ∑ o, best n (P.next h a o) (σ ᵥ* P.K h a o)

def first (n : ℕ) (h : H) (σ : S → ℝ) (a : A) :=
  σ ⬝ᵥ P.price h a + ∑ o, P.best n (P.next h a o) (σ ᵥ* P.K h a o)

theorem local_max (n : ℕ) (h : H) (σ : S → ℝ) :
    (∀ a, P.first n h σ a ≤ P.best (n+1) h σ) ∧
    ∃ a, P.first n h σ a = P.best (n+1) h σ := by
  change (∀ a, P.first n h σ a ≤ univ.sup' univ_nonempty (P.first n h σ)) ∧
    ∃ a, P.first n h σ a = univ.sup' univ_nonempty (P.first n h σ)
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty (P.first n h σ)
  exact ⟨fun _ => le_sup' _ (mem_univ _),a,ha.symm⟩

theorem attained (n : ℕ) (h : H) (σ : S → ℝ) :
    ∃ t : Tree A O n, P.score t h σ = P.best n h σ := by
  induction n generalizing h σ with
  | zero => exact ⟨.leaf,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := (P.local_max n h σ).2
    choose d hd using fun o => ih (P.next h a o) (σ ᵥ* P.K h a o)
    exact ⟨.node a d,by simp [score,hd,←ha,first]⟩

def regret {n : ℕ} (t : Tree A O n) (h : H) (σ : S → ℝ) : ℝ :=
  match t with
  | .leaf => 0
  | .node (n:=k) a d => P.best (k+1) h σ-P.first k h σ a +
    ∑ o, regret (d o) (P.next h a o) (σ ᵥ* P.K h a o)

theorem telescoping {n : ℕ} (t : Tree A O n) (h : H) (σ : S → ℝ) :
    0 ≤ P.regret t h σ ∧ P.regret t h σ = P.best n h σ-P.score t h σ := by
  induction t generalizing h σ with
  | leaf => simp [regret,best,score]
  | @node k a d ih =>
    rw [regret]
    refine ⟨add_nonneg (sub_nonneg.mpr ((P.local_max k h σ).1 a))
      (sum_nonneg fun o _ => (ih o _ _).1),?_⟩
    simp_rw [fun o h σ => (ih o h σ).2]
    rw [sum_sub_distrib,score,first];ring

theorem zero (n : ℕ) (h : H) : P.best n h 0 = 0 := by
  induction n generalizing h with
  | zero => simp [best]
  | succ n ih => simp [best,ih]

end Problem
end RenewableSelfRevision.Ensemble
