import RenewableSelfRevision.Ensemble.Ages

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

theorem bound_reuse (M : ℕ) (s : List Bool) (n k : ℕ) :
    0 ≤ T.reused M s n k ∧ T.reused M s n k ≤ T.unrestricted M s.length n := by
  have hp := T.hb.trans T.inlet.hv
  have hs := (powered_order T.nn T.init hp).pos hp
  have hb := T.hb
  constructor
  · rw [←avg_const u q n 0]
    refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
    intro w _
    dsimp only
    split
    · refine (T.test_pos (f:=fun _ => 0) (fun _ => le_rfl) w).trans ?_
      rw [calls_trace]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (T.record_mono w
        (fun _ _ _ => by split <;> simp) i) (T.init i)
    exact le_rfl
  refine avg_mono T.hu.1.le T.hu.2.le T.hq.1.le T.hq.2.le ?_
  intro w hw
  dsimp only
  split
  · rename_i h
    rw [show uses M s.length w = offers w from h,←hw,←T.call_weight,calls_trace]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (T.record_mono w
      (fun _ _ _ => by split <;> simp) i) (T.init i)
  exact mul_nonneg (pow_pos hb _).le (hs _).le

theorem reuse_eligible (h : ℕ → ℕ) (hc : ∀ M, h M ≤ M)
    (hi : ∀ M, 1 ≤ M → 1 ≤ h M) {m : ℕ} (hm : 0 < m) :
    T.Eligible m (fun M n => T.reused M (List.replicate (h M) false) n (n/(2*m))) := by
  obtain ⟨U,hU,hu⟩ := (T.prepaid h hc hi m).1.hi
  refine ⟨fun _ _ => (T.bound_reuse ..).1,⟨U,hU,fun M n => ?_⟩,⟨1,one_pos,fun M n hM ht => ?_⟩⟩
  · obtain ⟨i,hi,he⟩ := hu M n
    exact ⟨i,hi,(T.bound_reuse ..).2.trans (by simpa using he)⟩
  refine ⟨_,hi M hM,hc M,?_⟩
  rw [one_mul]
  simpa using T.reuse (List.replicate (h M) false) (by simpa using hc M) hm ht

/-- A terminal challenge can begin after a paid passive receipt.
It does not condition on the earlier return count. -/
theorem append_challenge (t : ℕ) :
    ∃ c > (0:ℝ), ∀ i, c ≤ flag u q (false,true) * b *
      ((((u*q) • T.J)^t) *ᵥ 1) i := by
  have hn : NN ((u*q) • T.J) := fun i j =>
    mul_nonneg (mul_nonneg T.hu.1.le T.hq.1.le) (T.marked i j)
  have he : (u*q*l/2) • (1:S→ℝ) ≤ ((u*q) • T.J) *ᵥ 1 := by
    rw [smul_mulVec]
    intro i
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (T.turns i) (mul_nonneg T.hu.1.le T.hq.1.le)
  have hh := (T.next_start 1 one_pos 0)
  have hg := mul_pos T.hu.1 T.hq.1
  have hl := T.hb.trans T.hl
  have hu := subvector hn (by positivity) he t
  refine ⟨_,mul_pos hh.2.2.2 (pow_pos (half_pos (mul_pos hg hl)) t),fun i => ?_⟩
  rw [hh.2.2.1]
  exact mul_le_mul_of_nonneg_left (by simpa using hu i) hh.2.2.2.le
end RenewableSelfRevision.Ensemble.Machine
