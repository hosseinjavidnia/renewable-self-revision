import RenewableSelfRevision.Supply.Powered
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Geometric decay from vanishing finite-rank translates. This uses
only the observable space, which can be smaller than the state space. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Orbit
open Finset Module Submodule Filter Topology
open scoped Classical

def shift (y : ℕ → ℝ) (i j : ℕ) := y (i+j)
def small (y : ℕ → ℝ) := FiniteDimensional ℝ (span ℝ (Set.range (shift y)))
def fast (y : ℕ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧ ∀ n : ℕ, |y n| ≤ C * r^n

variable {y : ℕ → ℝ}

theorem contraction (hy : small y) (ht : Tendsto y atTop (𝓝 0)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, ∀ b : ℝ, 0 ≤ b →
      (∀ j < n, |y (j+m)| ≤ b) → |y (n+m)| ≤ b/2 := by
  obtain ⟨ι,f,_,hs,hi⟩ := exists_linearIndependent' ℝ (shift y)
  let V := span ℝ (Set.range (shift y ∘ f))
  let a := fun n => (⟨shift y n, by
    change shift y n ∈ span ℝ (Set.range (shift y ∘ f))
    rw [hs]
    exact subset_span (Set.mem_range_self n)⟩ : V)
  have ha : Tendsto a atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro j
    exact ht.comp (tendsto_add_atTop_nat j)
  let b := Basis.span hi
  haveI : FiniteDimensional ℝ V := by unfold V; rw [hs]; exact hy
  letI : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  have hc : Continuous (fun x : V => ∑ i, |b.equivFun x i|) := by
    exact continuous_finset_sum _ (fun i _ =>
      ((continuous_apply i).comp (continuous_equivFun_basis b)).abs)
  have hu : ∀ᶠ n in atTop, ∑ i, |b.equivFun (a n) i| < 1/2 :=
    (hc.continuousAt.tendsto.comp ha).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n,he,hn⟩ := (hu.and (eventually_gt_atTop (univ.sup f))).exists
  refine ⟨n,lt_of_le_of_lt (Nat.zero_le _) hn,?_⟩
  intro m c hc' h
  have hh := congrArg (fun x : V => x.val m) (b.sum_repr (a n))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,
    smul_eq_mul,b,Basis.span_apply,Function.comp_apply,a,shift] at hh
  rw [←hh]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hlim := mul_le_mul_of_nonneg_right he.le hc'
  rw [sum_mul,show 1/2*c=c/2 by ring] at hlim
  refine le_trans (sum_le_sum fun i hi' => ?_) hlim
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ ((le_sup hi').trans_lt hn)) (abs_nonneg _)
end RenewableSelfRevision.Supply.Orbit
