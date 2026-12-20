import RenewableSelfRevision.Supply.Thetas

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}

theorem extend_pos (nn : NN K) (hu : 0 ≤ ν) {n m : ℕ} (hm : n ≤ m)
    (hp : 0 < survival K ν m) : 0 < survival K ν n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨c,hc,h⟩ := finite_bound ((K^k) *ᵥ 1)
  have he : survival K ν (n+k) ≤ c*survival K ν n := by
    rw [survival,pow_add,←mulVec_mulVec,survival,←smul_eq_mul,←dotProduct_smul,
      ←mulVec_smul]
    have hn := monotone_vec (pow_nn nn n) (show (K^k) *ᵥ 1 ≤ c • (1 : S → ℝ)
      from fun i => by simpa using h i)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i) (hu i)
  exact pos_of_mul_pos_right (hp.trans_le he) hc.le

theorem powered_order (nn : NN K) (hu : 0 ≤ ν) (hr : 0 < peak K ν) :
    powerBounds (survival K ν) (peak K ν) (exponent K ν) := by
  have hr' : 0 < rootprice K ν := by simpa [rootprice,abs_of_nonneg hu]
  have hc := (signed_order nn hr').mpr (fun t _ => residue_pos nn hr' hu t)
  rw [rootprice,abs_of_nonneg hu] at hc
  apply include_early hr _ hc
  intro n
  obtain ⟨c,_,hp,_,hh⟩ := hc
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop n).and hh).exists
  exact extend_pos nn hu hm ((mul_pos hp (term_pos hr _ m)).trans_le hm'.1)

theorem signed_zero (nn : NN K) (hr : rootprice K ν = 0)
    (n : ℕ) (hn : Fintype.card S ≤ n) : survival K ν n = 0 := by
  apply abs_nonpos_iff.mp
  rw [←zero_peak nn (abs_nonneg ν) hr n hn,survival,survival,dotProduct,dotProduct]
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [abs_mul,Pi.abs_apply,abs_of_nonneg
      (vec_nn (pow_nn nn n) (u:=1) (fun _ => one_pos.le) i)]

theorem cancellation (n : ℕ) :
    survival (1 : Matrix Bool Bool ℝ) (fun i => if i then -1 else 1) n = 0 := by
  simp [survival,dotProduct]

end RenewableSelfRevision.Supply
