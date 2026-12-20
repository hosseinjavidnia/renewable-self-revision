import RenewableSelfRevision.Allocation.Packets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Binding the packet assignment to the row and column accounts. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)

structure Served {R : Type*} [AddCommMonoid R] [LE R] (s : I → R) (d : J → R)
    (x : J → I → R) : Prop where
  nn : ∀ j i, 0 ≤ x j i
  link : ∀ j i, i ∉ N j → x j i = 0
  stages : ∀ j, ∑ i, x j i = d j
  stocks : ∀ i, ∑ j, x j i ≤ s i

theorem necessary {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {s : I → R} {d : J → R} {x : J → I → R} (h : Served N s d x) :
    condition N s d := by
  intro U
  have he (j) (hj : j ∈ U) : d j = ∑ i ∈ U.biUnion N, x j i := by
    rw [← h.stages]
    refine (sum_subset (subset_univ _) ?_).symm
    exact fun i _ hi => h.link j i fun ha => hi (mem_biUnion.mpr ⟨j,hj,ha⟩)
  rw [sum_congr rfl he,sum_comm]
  exact sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun j _ _ => h.nn j i)).trans (h.stocks i)

variable {s : I → ℕ} {d : J → ℕ}

def amount (f : Units d → Units s) (j : J) (i : I) :=
  ∑ a : Fin (d j), if (f ⟨j,a⟩).1 = i then 1 else (0:ℕ)

theorem integer (h : condition N s d) : ∃ x, Served N s d x := by
  obtain ⟨f,hi,hf⟩ := assign N h
  refine ⟨amount f,fun _ _ => Nat.zero_le _,?_,?_,?_⟩
  · intro j i he
    unfold amount
    refine sum_eq_zero fun a _ => if_neg ?_
    intro heq
    exact he (heq ▸ hf ⟨j,a⟩)
  · intro j
    rw [show (∑ i, amount f j i) = ∑ a : Fin (d j), ∑ i,
      if (f ⟨j,a⟩).1 = i then 1 else (0:ℕ) from sum_comm]
    simp
  · intro i
    have hu : ∑ j, amount f j i = ∑ z : Units d, if (f z).1 = i then 1 else (0:ℕ) := by
      rw [Fintype.sum_sigma]; rfl
    rw [hu,← sum_filter]
    let U := univ.filter (fun z : Units d => (f z).1 = i)
    have hh : U.image f ⊆ roster s {i} := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      rw [present,mem_singleton]
      exact (mem_filter.mp ha).2
    have hx := card_le_card hh
    rw [card_image_of_injective _ hi,size,sum_singleton] at hx
    simpa [U] using hx

theorem packet_test : (∃ x, Served N s d x) ↔ condition N s d :=
  ⟨fun ⟨_,h⟩ => necessary N h,integer N⟩

end RenewableSelfRevision.Allocation
