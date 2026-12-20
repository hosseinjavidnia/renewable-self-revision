import RenewableSelfRevision.SupplyAudit.Orbit

noncomputable section
namespace RenewableSelfRevision.Supply.Orbit
open Finset Module Submodule Filter Topology
open scoped Classical
variable {y : ℕ → ℝ}

theorem decay (hy : small y) (ht : Tendsto y atTop (𝓝 0)) : fast y := by
  obtain ⟨k,hk,h⟩ := contraction hy ht
  have hc : Continuous (fun x : ℝ => x^k) := by fun_prop
  have he : ∀ᶠ x : ℝ in 𝓝[<] 1, 1/2 < x^k :=
    hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨r,h1,hr,h2⟩ := (he.and ((show ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x from
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)).and
      (show ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 from self_mem_nhdsWithin))).exists
  let C := 1 + ∑ j ∈ range k, |y j| / r^j
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => by positivity)
  refine ⟨r,C,hr,h2,hC,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n k with hn|hn
    · rw [←div_le_iff₀ (pow_pos hr n)]
      exact (single_le_sum (f:=fun i => |y i| / r^i) (fun _ _ => by positivity)
        (mem_range.mpr hn)).trans (le_add_of_nonneg_left one_pos.le)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hu := h m (C*r^m) (by positivity) (fun j hj => (ih (j+m) (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h2.le (by omega)) hC.le))
    rw [pow_add,mul_comm (r^k),←mul_assoc]
    exact hu.trans ((show C*r^m/2 = C*r^m*(1/2) by ring).trans_le
      (mul_le_mul_of_nonneg_left h1.le (by positivity)))

theorem small.of_le {V : Submodule ℝ (ℕ → ℝ)} [FiniteDimensional ℝ V]
    (h : ∀ i, shift y i ∈ V) : small y :=
  Submodule.finiteDimensional_of_le (S₂:=V) (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i))

theorem small.forward (hy : small y) (k : ℕ) : small (shift y k) := by
  let V := span ℝ (Set.range (shift y))
  haveI : FiniteDimensional ℝ V := hy
  apply small.of_le (V:=V)
  intro i
  rw [show shift (shift y k) i = shift y (k+i) by ext; simp [shift,Nat.add_assoc]]
  exact subset_span (Set.mem_range_self _)

theorem small.minus {z : ℕ → ℝ} (hy : small y) (hz : small z) :
    small (fun n => y n - z n) := by
  let V := span ℝ (Set.range (shift y))
  let W := span ℝ (Set.range (shift z))
  haveI : FiniteDimensional ℝ V := hy
  haveI : FiniteDimensional ℝ W := hz
  apply small.of_le (V:=V ⊔ W)
  intro n
  exact sub_mem (show shift y n ∈ V ⊔ W from
    mem_sup_left (subset_span (Set.mem_range_self n))) (show shift z n ∈ V ⊔ W from
    mem_sup_right (subset_span (Set.mem_range_self n)))

end RenewableSelfRevision.Supply.Orbit
