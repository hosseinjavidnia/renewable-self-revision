import RenewableSelfRevision.Supply.Cyclic

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S T : Type*} [Fintype S] [Fintype T] {c z : ℝ}

theorem Reset.tail (R : Reset S T) (hc : 0 ≤ c)
    (hn : R.N *ᵥ 1 ≤ c • (1 : S → ℝ)) (hu : R.U *ᵥ 1 ≤ 1) (hv : R.V *ᵥ 1 ≤ 1)
    (k : ℕ) (i : T) : (R.first k *ᵥ 1) i ≤ c^k := by
  have he : (R.N^k) *ᵥ (R.U *ᵥ 1) ≤ c^k • (1:S → ℝ) :=
    (monotone_vec (pow_nn R.hn _) hu).trans fun j =>
      super_power R.hn hc (v:=1) (fun j _ => hn j) k (full _ _)
  rw [Reset.first,←mulVec_mulVec,←mulVec_mulVec]
  refine (R.hv.compare he i).trans ?_
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_right (pow_nonneg hc k) (hv i)

namespace Family
variable {Y : Type} [Fintype Y] (D : Family Y)

structure Cut (c : ℝ) : Prop where
  nn : 0 ≤ c
  live : ∀ M, (D.chart M).N *ᵥ 1 ≤ c • (1 : D.S M → ℝ)
  done : ∀ M, (D.chart M).U *ᵥ 1 ≤ 1
  insert : ∀ M, (D.chart M).V *ᵥ 1 ≤ 1

theorem row (h : D.Cut c) (k : ℕ) (i : Y) : (D.kernel k *ᵥ 1) i ≤ c^k := by
  obtain ⟨M,hm⟩ := (D.fit k).exists
  rw [←hm]
  exact Reset.tail _ h.nn (h.live M) (h.done M) (h.insert M) _ _

def tail (z c : ℝ) (n : ℕ) := z*(z*c)^n/(1-z*c)

theorem tail_step (hz : z*c < 1) (k : ℕ) :
    tail z c (k+1) + z^(k+1)*c^k = tail z c k := by
  have hh := sub_pos.mpr hz
  simp only [tail,pow_succ,mul_pow]
  field_simp
  ring

theorem truncation (h : D.Cut c) (hz : 0 ≤ z) (hu : z*c < 1) {n m : ℕ}
    (hn : n ≤ m) (i : Y) :
    (D.trial z m *ᵥ 1) i + tail z c m ≤ (D.trial z n *ᵥ 1) i + tail z c n := by
  induction m,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [trial,sum_range_succ,Matrix.add_mulVec,Pi.add_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul]
    change (D.trial z k *ᵥ 1) i + _ + _ ≤ _
    have hl := mul_le_mul_of_nonneg_left (D.row h k i) (pow_nonneg hz (k+1))
    linarith [tail_step hu k]

theorem enclosure (h : D.Cut c) (hz : 0 ≤ z) (hu : z*c < 1)
    (n m : ℕ) (i j : Y) : D.trial z m i j ≤ D.trial z n i j + tail z c n := by
  have ht (a : ℕ) : 0 ≤ tail z c a :=
    div_nonneg (mul_nonneg hz (pow_nonneg (mul_nonneg hz h.nn) _)) (sub_pos.mpr hu).le
  have hi {a b : ℕ} (he : a ≤ b) (j : Y) : D.trial z a i j ≤ D.trial z b i j := by
    rw [trial,trial,Matrix.sum_apply,Matrix.sum_apply]
    exact sum_le_sum_of_subset_of_nonneg (range_mono he)
      (fun k _ _ => mul_nonneg (pow_nonneg hz _) (D.nonnegative k i j))
  rcases le_total m n with he|he
  · exact (hi he _).trans (le_add_of_nonneg_right (ht _))
  have hh := single_le_sum (f:=fun k => D.trial z m i k - D.trial z n i k)
    (fun k _ => sub_nonneg.mpr (hi he k)) (mem_univ j)
  rw [sum_sub_distrib] at hh
  have hp := D.truncation h hz hu he i
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one] at hp
  linarith [ht m]

theorem certified (h : D.Cut c) (hz : 0 ≤ z) (hu : z*c < 1) (n : ℕ)
    (he : rho (Matrix.of fun i j => D.trial z n i j + tail z c n) ≤ 1) : ¬ D.passes z := by
  rintro ⟨m,hm⟩
  exact hm.not_ge ((monotone (D.pos_trial hz m) (D.enclosure h hz hu n m)).trans he)

end Family
end RenewableSelfRevision.Supply
