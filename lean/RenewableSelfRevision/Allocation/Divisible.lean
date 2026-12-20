import RenewableSelfRevision.Allocation.Rounded
import Mathlib.Topology.Sequences

/-! Compactness gives a feasible real allocation, including zero margins.
No stock is reused at a later stage. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)
variable {s : I → ℝ} {d : J → ℝ} {x : J → I → ℝ}

theorem fractional (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (h : condition N s d) :
    ∃ x, Served N s d x := by
  choose z hn he hr hc using approximate N hs hd h
  have hb (n : ℕ) : z n ∈ Set.Icc (0:J → I → ℝ) (fun _ i => s i + 1) := by
    refine ⟨hn n,fun j i => ?_⟩
    exact (single_le_sum (f:=fun a => z n a i) (fun a _ => hn n a i) (mem_univ j)).trans
      ((hc n i).trans (add_le_add_left (tol_small n) _))
  obtain ⟨x,hx,p,hp,ht⟩ := isCompact_Icc.tendsto_subseq hb
  have hl (j : J) (i : I) : Tendsto (fun n => z (p n) j i) atTop (𝓝 (x j i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht j) i
  have hh := tol_limit.comp hp.tendsto_atTop
  refine ⟨x,hx.1,?_,?_,?_⟩
  · intro j i hi
    exact tendsto_nhds_unique (hl j i)
      (tendsto_const_nhds.congr fun n => (he (p n) j i hi).symm)
  · intro j
    have hu := tendsto_finset_sum univ (fun i _ => hl j i)
    have h1 := hh.const_sub (d j)
    rw [sub_zero] at h1
    exact le_antisymm (le_of_tendsto hu (.of_forall fun n => (hr (p n) j).2))
      (le_of_tendsto_of_tendsto h1 hu (.of_forall fun n => (hr (p n) j).1))
  · intro i
    have hu := tendsto_finset_sum univ (fun j _ => hl j i)
    have h1 := hh.const_add (s i)
    rw [add_zero] at h1
    exact le_of_tendsto_of_tendsto hu h1 (.of_forall fun n => hc (p n) i)

theorem flow_test (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) :
    (∃ x, Served N s d x) ↔ condition N s d :=
  ⟨fun ⟨_,h⟩ => necessary N h, fractional N hs hd⟩

theorem stage (h : Served N s d x) (P : Finset J) (j : J) (hj : j ∉ P) (i : I) :
    x j i ≤ s i - ∑ l ∈ P, x l i := by
  rw [le_sub_iff_add_le,← sum_insert (f:=fun a => x a i) hj]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ (insert j P))
    (fun l _ _ => h.nn l i)).trans (h.stocks i)

end RenewableSelfRevision.Allocation
