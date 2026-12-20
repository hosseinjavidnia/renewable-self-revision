import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Topology.Instances.Real.Lemmas

/-! Each stock unit may be assigned to only one stage, irrespective of how
many neighbourhoods contain it. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)

def condition {R : Type*} [AddCommMonoid R] [LE R] (s : I → R) (d : J → R) :=
  ∀ U : Finset J, ∑ j ∈ U, d j ≤ ∑ i ∈ U.biUnion N, s i

abbrev Units {K : Type*} (d : K → ℕ) := Σ j : K, Fin (d j)

def roster {K : Type*} (d : K → ℕ) (U : Finset K) : Finset (Units d) :=
  U.sigma fun _ => univ

theorem size {K : Type*} (d : K → ℕ) (U : Finset K) :
    (roster d U).card = ∑ j ∈ U, d j := by simp [roster,card_sigma]

theorem present {K : Type*} (d : K → ℕ) (U : Finset K) (z : Units d) :
    z ∈ roster d U ↔ z.1 ∈ U := by simp [roster]

variable {s : I → ℕ} {d : J → ℕ}

omit [Fintype I] [Fintype J] in
theorem gather (U : Finset (Units d)) :
    U.biUnion (fun x => roster s (N x.1)) = roster s ((U.image Sigma.fst).biUnion N) := by
  ext z
  rw [mem_biUnion,present,mem_biUnion]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x.1,mem_image_of_mem _ hx,(present ..).mp h⟩
  · rintro ⟨_,hj,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact ⟨x,hx,(present ..).mpr h⟩

omit [Fintype I] in
theorem assign (h : condition N s d) :
    ∃ f : Units d → Units s, Function.Injective f ∧ ∀ x, (f x).1 ∈ N x.1 := by
  let t (x : Units d) := roster s (N x.1)
  have hc : ∀ U : Finset (Units d), U.card ≤ (U.biUnion t).card := by
    intro U
    have hu : U ⊆ roster d (U.image Sigma.fst) :=
      fun x hx => (present ..).mpr (mem_image_of_mem _ hx)
    have hh := card_le_card hu
    rw [size] at hh
    unfold t
    rw [gather,size]
    exact hh.trans (h _)
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  exact ⟨f,hi,fun x => (present ..).mp (hf x)⟩

end RenewableSelfRevision.Allocation
