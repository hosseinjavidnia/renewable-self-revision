import RenewableSelfRevision.Ensemble.Drive

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive
open Sparse

variable (c : Drive)
def rate := one_factor c.base c.u c.v c.q
theorem gap : c.base < c.rate ∧ c.rate < 1 := by
  obtain ⟨hl,hh⟩ := one_gap c.base_pos c.hu c.excess c.valid_q
  have he : unrestricted c.base c.u c.v < c.v := by
    unfold unrestricted
    linarith [mul_pos (sub_pos.mpr c.hu.2) (sub_pos.mpr c.excess)]
  exact ⟨hl,hh.trans (he.trans c.ceiling)⟩

theorem positive {z : ℝ} (hz : 0 ≤ z) (i j : Bool) : 0 < c.tilt z i j := by
  by_cases h : i && j
  · obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp h
    simp [tilt,Supply.one]
    linarith [mul_pos (sub_pos.mpr c.hu.2) c.base_pos,
      mul_pos (sub_pos.mpr c.weighted) c.hq,mul_nonneg hz (mul_pos c.turn_pos c.hq).le]
  simp only [tilt,of_apply,if_neg h,sub_zero]
  exact one_positive c.base_pos c.hu c.excess c.valid_q i j

theorem nn {z : ℝ} (hz : 0 ≤ z) : NN (c.tilt z) :=
  fun i j => (c.positive hz i j).le

theorem access {z : ℝ} (hz : 0 ≤ z) (i j : Bool) : reach (c.tilt z) i j :=
  .single (c.positive hz i j)

theorem identity : rho (c.tilt 1) = c.rate := by rw [tilt_one];rfl

theorem drops {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : rho (c.tilt z) < c.rate := by
  obtain ⟨w,_,hp,_,he,_⟩ := irreducible (c.nn zero_le_one) (c.access zero_le_one)
  rw [c.identity,c.tilt_one] at he
  have he' (i : Bool) := congrFun he i
  simp only [Pi.smul_apply,smul_eq_mul] at he'
  have ht (i : Bool) :
      (c.tilt z *ᵥ w) i = c.rate*w i - (if i then (1-z)*c.flip*c.q*w true else 0) := by
    rw [←he']
    cases i <;> simp [tilt,mulVec,dotProduct]
    ring
  have hh := mul_pos (mul_pos (mul_pos (sub_pos.mpr hz.2) c.turn_pos) c.hq) (hp true)
  apply strict_super (c.nn hz.1) (c.access hz.1) hp
  · intro i
    rw [ht]
    exact sub_le_self _ (by split; exact hh.le; exact le_rfl)
  exact ⟨true,by simp [ht,hh]⟩

def certificate (m : ℕ) :=
  ∃ a A, 0 < a ∧ 0 < A ∧ ∀ᶠ n in atTop, ∀ i,
    a*c.rate^n ≤ c.marked.frequent n i (n/m) ∧ c.marked.frequent n i (n/m) ≤ A*c.rate^n

theorem certified {z d : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) (hd : 1 ≤ d)
    (h : d*rho (c.tilt z) < c.rate)
    {m : ℕ} (hm : ∀ n : ℕ, 1 ≤ d^n*z^(n/m)) : c.certificate m := by
  rw [←identity] at h
  simpa only [c.identity,certificate] using
    c.marked.many hz (c.project 1) (c.project z) (c.nn zero_le_one) (c.access zero_le_one)
      (c.nn hz.1.le) (c.access hz.1.le) hd h (· / m) hm

theorem frequent : ∃ m : ℕ, 0 < m ∧ c.certificate m := by
  obtain ⟨d,m,hd,h,hm,h'⟩ :=
    Marked.slack (c.drops (z:=1/2) (by norm_num)) (z:=1/2) (by norm_num)
  exact ⟨m,hm,c.certified (z:=1/2) (by norm_num) hd.le h h'⟩

theorem working :
    ∃ a A, 0 < a ∧ 0 < A ∧ ∀ (i : Bool) (n : ℕ),
      a*c.rate^n ≤ runs c.base c.u c.v c.q n i ∧ runs c.base c.u c.v c.q n i ≤ A*c.rate^n := by
  simpa only [c.identity,tilt_one,runs_eq] using
    irreducible_power (c.nn zero_le_one) (c.access zero_le_one)
end RenewableSelfRevision.Ensemble.Drive
