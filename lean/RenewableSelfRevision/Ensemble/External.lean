import RenewableSelfRevision.Ensemble.Memory

open Finset Matrix
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {S H A O I : Type*} [Fintype S] [Fintype O]

namespace Problem
variable (P : Problem S H A O)

/-- Conditioning after the first command. Summing substochastic kernels
keeps the lost paths' charges in the immediate payoff. -/
def column {n : ℕ} (h : H) (t : Tree A O n) : S → ℝ :=
  match t with
  | .leaf => P.finish h
  | .node a d => P.price h a +
    ∑ o, P.K h a o *ᵥ column (P.next h a o) (d o)

theorem exact_score {n : ℕ} (t : Tree A O n) (h : H) (σ : S → ℝ) :
    P.score t h σ = σ ⬝ᵥ P.column h t := by
  induction t generalizing h σ with
  | leaf => simp [column,score]
  | node a d ih =>
    rw [score,column,dotProduct_add,dotProduct_sum]
    exact congrArg (_+·) (sum_congr rfl fun o _ => (ih o _ _).trans (dotProduct_mulVec ..).symm)

theorem prior [Fintype I] (π : I → ℝ) (ν : I → S → ℝ)
    {n : ℕ} (t : Tree A O n) (h : H) :
    P.score t h (∑ i, π i • ν i) = ∑ i, π i * P.score t h (ν i) := by
  simp_rw [exact_score,sum_dotProduct,smul_dotProduct,smul_eq_mul]

end Problem

def two (P : Matrix S S ℝ) := P *ᵥ (P *ᵥ 1)

theorem tests (P : Matrix S S ℝ) (i : S) :
    two P i = ∑ j, ∑ k, P i j * P j k := by
  simp [two,mulVec,dotProduct,mul_sum]

/- Every hardware parameter and realizable paid randomizer is part of
the finite design. Independent layouts are averaged only after scoring. -/
variable {D J : Type*} [Fintype D] [Fintype J]

structure Result (J : Type*) where
  survival : ℝ
  cost : J → ℝ

def utility (c : J → ℝ) (z : Result J) := z.survival - c ⬝ᵥ z.cost

theorem price_test (x y : Result J) (c : J → ℝ) :
    utility c y < utility c x ↔ c ⬝ᵥ (x.cost-y.cost) < x.survival-y.survival := by
  rw [utility,utility,dotProduct_sub]
  constructor <;> intro <;> linarith

def available (r : D → Result J) (valid : D → Prop) (cap : J → ℝ) :=
  Finset.univ.filter fun i => valid i ∧ (r i).cost ≤ cap

theorem against (r : D → Result J) (valid : D → Prop) (c cap : J → ℝ) (y : Result J) :
    (∀ x ∈ available r valid cap, utility c (r x) < utility c y) ↔
      ∀ x, valid x → (r x).cost ≤ cap →
        c ⬝ᵥ (y.cost-(r x).cost) < y.survival-(r x).survival := by
  simp [available,price_test]

theorem best [Fintype A] (v : O → A → ℝ)
    (w : O → ℝ) (hw : ∀ o, 0 ≤ w o) [Nonempty A] :
    let per := fun o => univ.sup' univ_nonempty (v o)
    let blind := fun a => ∑ o, w o * v o a
    let gain := (∑ o, w o * per o) - univ.sup' univ_nonempty blind
    0 ≤ gain ∧ (gain = 0 ↔ ∃ a, ∀ o, 0 < w o → v o a = per o) := by
  intro per blind gain
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' univ_nonempty blind
  have he (o : O) (a : A) : v o a ≤ per o := le_sup' _ (mem_univ _)
  have hl (a : A) : blind a ≤ ∑ o, w o * per o :=
    sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (he o _) (hw o)
  refine ⟨sub_nonneg.mpr (hb.le.trans (hl b)),?_⟩
  rw [show gain = _ from rfl,sub_eq_zero,hb]
  constructor
  · intro hh
    refine ⟨b,fun o ho => ?_⟩
    by_contra h'
    have hlt : blind b < ∑ o, w o * per o :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (he j _) (hw j))
        ⟨o,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (he o b) h') ho⟩
    exact hlt.ne hh.symm
  rintro ⟨a,ha⟩
  apply le_antisymm _ (hl b)
  rw [←hb]
  apply le_trans _ (le_sup' blind (mem_univ a))
  refine sum_le_sum fun i _ => ?_
  rcases (hw i).eq_or_lt with he|hi
  · simp [←he]
  rw [ha i hi]

end RenewableSelfRevision.Ensemble
