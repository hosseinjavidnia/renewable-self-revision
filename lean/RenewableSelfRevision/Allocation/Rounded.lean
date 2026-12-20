import RenewableSelfRevision.Allocation.Integral
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-! Conservative approximation of the feasible demand by packets.
Supplies are rounded up and demands down only for the compactness proof. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)
variable {s : I → ℝ} {d : J → ℝ} {x : J → I → ℝ}

def unit (n : ℕ) := (n:ℝ)+1
theorem unit_ge (n : ℕ) : 1 ≤ unit n := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem unit_pos (n : ℕ) : 0 < unit n := zero_lt_one.trans_le (unit_ge n)
def lo (n : ℕ) (x : ℝ) := ⌊unit n*x⌋₊
def hi (n : ℕ) (x : ℝ) := ⌈unit n*x⌉₊

omit [Fintype I] [Fintype J] in
theorem relax (hd : ∀ j, 0 ≤ d j) (h : condition N s d) (n : ℕ) :
    condition N (hi n ∘ s) (lo n ∘ d) := by
  intro U
  have hh : ∑ j ∈ U, (lo n (d j):ℝ) ≤ ∑ i ∈ U.biUnion N, (hi n (s i):ℝ) := by
    have hu := mul_le_mul_of_nonneg_left (h U) (unit_pos n).le
    rw [mul_sum,mul_sum] at hu
    exact (sum_le_sum (fun j _ => Nat.floor_le (mul_nonneg (unit_pos n).le (hd j)))).trans
      (hu.trans (sum_le_sum fun i _ => Nat.le_ceil _))
  simp only [Function.comp_apply]
  exact_mod_cast hh

def tolerance (n : ℕ) := 1/unit n

theorem tol_small (n : ℕ) : tolerance n ≤ 1 :=
  div_le_self zero_le_one (unit_ge n)

theorem tol_limit : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximate (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (h : condition N s d) (n : ℕ) :
    ∃ x : J → I → ℝ, (∀ j i, 0 ≤ x j i) ∧ (∀ j i, i ∉ N j → x j i = 0) ∧
      (∀ j, d j - tolerance n ≤ ∑ i, x j i ∧ ∑ i, x j i ≤ d j) ∧
      (∀ i, ∑ j, x j i ≤ s i + tolerance n) := by
  obtain ⟨z,hz⟩ := integer N (relax N hd h n)
  have hn := unit_pos n
  refine ⟨fun j i => (z j i:ℝ) / unit n,fun _ _ => by positivity,?_,?_,?_⟩
  · intro j i hi
    simp [hz.link j i hi]
  · intro j
    rw [← sum_div,← Nat.cast_sum,hz.stages]
    simp only [Function.comp_apply,tolerance,lo,le_div_iff₀ hn,div_le_iff₀ hn]
    rw [sub_mul,div_mul_cancel₀ _ hn.ne',mul_comm (d j)]
    exact ⟨by linarith [Nat.lt_floor_add_one (unit n*d j)], Nat.floor_le (mul_nonneg hn.le (hd j))⟩
  · intro i
    rw [← sum_div,← Nat.cast_sum,div_le_iff₀ hn,add_mul,tolerance,div_mul_cancel₀ _ hn.ne',
      mul_comm (s i)]
    exact (Nat.cast_le.mpr (hz.stocks i)).trans
      (Nat.ceil_lt_add_one (mul_nonneg hn.le (hs i))).le

end RenewableSelfRevision.Allocation
