import Mathlib.Algebra.BigOperators.Field
import RenewableSelfRevision.Boundary.Menu
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

noncomputable section
namespace RenewableSelfRevision.Boundary
open Finset
open scoped Classical

structure Mass (X : Type*) [Fintype X] where
  p : X → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Mass
variable {X Y : Type*} [Fintype X] [Fintype Y]

def avg (P : Mass X) (v : X → ℝ) := ∑ x, P.p x * v x

def plans (P : Mass X) (Q : Mass Y) : Set (X → Y → ℝ) :=
  {γ | (∀ i j, 0 ≤ γ i j) ∧ (∀ i, ∑ j, γ i j = P.p i) ∧ ∀ j, ∑ i, γ i j = Q.p j}

def cost (γ : X → Y → ℝ) (W : X → Y → ℝ) := ∑ i, ∑ j, γ i j * W i j

variable {P : Mass X} {Q : Mass Y} {γ : X → Y → ℝ}

theorem atom_bound (P : Mass X) (x : X) : P.p x ≤ 1 :=
  (single_le_sum (f:=P.p) (fun i _ => P.nn i) (mem_univ x)).trans_eq P.total

theorem product (P : Mass X) (Q : Mass Y) : (fun i j => P.p i * Q.p j) ∈ plans P Q := by
  refine ⟨fun i j => mul_nonneg (P.nn i) (Q.nn j),fun i => ?_,fun j => ?_⟩
  · rw [←mul_sum,Q.total,mul_one]
  rw [←sum_mul,P.total,one_mul]

theorem plan_bound (h : γ ∈ plans P Q) (i : X) (j : Y) : γ i j ≤ P.p i :=
  (single_le_sum (f:=γ i) (fun k _ => h.1 i k) (mem_univ j)).trans_eq (h.2.1 i)

theorem compact (P : Mass X) (Q : Mass Y) : IsCompact (plans P Q) := by
  have hc : IsClosed (plans P Q) := by
    simp only [plans,Set.setOf_and,Set.setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const))
  refine (isCompact_Icc (a:=(0:X → Y → ℝ)) (b:=fun _ _ => 1)).of_isClosed_subset hc ?_
  exact fun _ h => ⟨h.1,fun i j => (plan_bound h i j).trans (P.atom_bound i)⟩

theorem monotone (h : γ ∈ plans P Q) {V W : X → Y → ℝ} (le : ∀ i j, V i j ≤ W i j) :
    cost γ V ≤ cost γ W :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le i j) (h.1 _ _)

theorem preserve (h : γ ∈ plans P Q) (u : X → ℝ) (v : Y → ℝ) :
    cost γ (fun i j => (u i + v j)/2) = (P.avg u + Q.avg v)/2 := by
  have hl : ∑ i, ∑ j, γ i j * u i = P.avg u := by simp only [←sum_mul,h.2.1,avg]
  have hr : ∑ i, ∑ j, γ i j * v j = Q.avg v := by rw [sum_comm]; simp only [←sum_mul,h.2.2,avg]
  simp only [cost,←mul_div_assoc,mul_add,←sum_div,sum_add_distrib,hl,hr]

def minimum (Γ : Set (X → Y → ℝ)) (W : X → Y → ℝ) := sInf ((fun g => cost g W) '' Γ)

theorem attained {Γ : Set (X → Y → ℝ)} (hc : IsCompact Γ) (hn : Γ.Nonempty)
    (W : X → Y → ℝ) :
    ∃ γ ∈ Γ, minimum Γ W = cost γ W := by
  obtain ⟨g,hg,h⟩ := hc.exists_isMinOn hn
    (show ContinuousOn (fun g => cost g W) Γ by unfold cost; fun_prop)
  refine ⟨g,hg,IsLeast.csInf_eq ⟨⟨g,hg,rfl⟩,?_⟩⟩
  rintro _ ⟨g',hg',rfl⟩
  exact h hg'

theorem optimum (P : Mass X) (Q : Mass Y) (W : X → Y → ℝ) :
    ∃ γ ∈ plans P Q, minimum (plans P Q) W = cost γ W :=
  attained (compact P Q) ⟨_,product P Q⟩ W

theorem infimum {Γ : Set (X → Y → ℝ)} (sub : Γ ⊆ plans P Q)
    (W : X → Y → ℝ) (g : X → Y → ℝ) (hg : g ∈ Γ) :
    minimum Γ W ≤ cost g W := by
  have hc := (compact P Q).image (show Continuous (fun g => cost g W) by unfold cost; fun_prop)
  exact csInf_le (hc.bddBelow.mono (Set.image_mono sub)) ⟨g,hg,rfl⟩

theorem lower {Γ : Set (X → Y → ℝ)} (hn : Γ.Nonempty) {W : X → Y → ℝ} {a : ℝ}
    (h : ∀ g ∈ Γ, a ≤ cost g W) : a ≤ minimum Γ W := by
  refine le_csInf (hn.image _) ?_
  rintro _ ⟨g,hg,rfl⟩
  exact h g hg

end Mass
end RenewableSelfRevision.Boundary
