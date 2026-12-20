import RenewableSelfRevision.Supply.ResetRate

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S : Type} [Fintype S] {K : Matrix S S ℝ}

def cyclic (G : S → S → Prop) := ∃ i j, G i j ∧ ReflTransGen G j i

theorem cycles (nn : NN K) : 0 < rho K ↔ cyclic (edge K) := by
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ := peak_pos hp
    obtain ⟨v,_,hv,_,he,_⟩ := vectors nn
    have hh : 0 < rowSum K (component K i) v i := by
      rw [he,hi]
      exact mul_pos hp (hv _)
    have hm (j : S) : 0 ≤ if j ∈ component K i then K i j * v j else 0 := by
      split
      · exact mul_nonneg (nn i _) (hv _).le
      exact le_rfl
    obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg fun j _ => hm j).mp hh
    by_cases h : j ∈ component K i
    · rw [if_pos h] at hj
      exact ⟨i,j,pos_of_mul_pos_left hj (hv _).le,h.2⟩
    simp [h] at hj
  rintro ⟨i,j,h,he⟩
  exact (root_positive nn ⟨.single h,he⟩ h).trans_le (root_le (full K i))

namespace Family
variable {T : Type} [Fintype T] (D : Family T) {z : ℝ} {n : ℕ}

def resetEdge (i j : T) := ∃ k, 0 < D.kernel k i j

theorem edges (hz : 0 < z) (n : ℕ) (i j : T) :
    edge (D.trial z n) i j ↔ ∃ k < n, 0 < D.kernel k i j := by
  rw [edge,trial,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hz.le _) (D.nonnegative k i j))]
  simp [mul_pos_iff_of_pos_left (pow_pos hz _)]

theorem full_edges :
    ∀ᶠ n in atTop, edge (D.trial 1 n) = D.resetEdge := by
  have he (i j : T) : ∀ᶠ n in atTop, edge (D.trial 1 n) i j ↔ D.resetEdge i j := by
    by_cases h : D.resetEdge i j
    · obtain ⟨k,hk⟩ := h
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [D.edges one_pos]
      exact iff_of_true ⟨k,hn,hk⟩ ⟨k,hk⟩
    exact Eventually.of_forall fun n => by
      rw [D.edges one_pos]
      exact ⟨fun ⟨k,_,hk⟩ => ⟨k,hk⟩,fun hh => absurd hh h⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with n hn
  exact funext fun i => funext fun j => propext (hn i j)

theorem scales_up (hz : 1 ≤ z) (n : ℕ) : z*rho (D.trial 1 n) ≤ rho (D.trial z n) := by
  have h := zero_le_one.trans hz
  rw [←scales (D.pos_trial zero_le_one _) h]
  refine monotone (scaled (D.pos_trial zero_le_one _) h) fun i j => ?_
  simp only [trial,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,one_pow,one_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ hz (show 1 ≤ k+1 by omega)) (D.nonnegative _ _ _)

theorem reset_cycle : (∃ z, 0 < z ∧ D.passes z) ↔ cyclic D.resetEdge := by
  constructor
  · rintro ⟨z,hz,n,hh⟩
    obtain ⟨i,j,hij,hji⟩ := (cycles (D.pos_trial hz.le n)).mp (zero_lt_one.trans hh)
    have he (s t) (h : edge (D.trial z n) s t) : D.resetEdge s t := by
      obtain ⟨k,_,hk⟩ := (D.edges hz _ s t).mp h
      exact ⟨k,hk⟩
    exact ⟨i,j,he i j hij,hji.lift id he⟩
  intro hc
  obtain ⟨n,hn⟩ := D.full_edges.exists
  rw [←hn] at hc
  have hp := (cycles (D.pos_trial zero_le_one n)).mpr hc
  let z := max 1 (2/rho (D.trial 1 n))
  have hz : 1 ≤ z := le_max_left _ _
  refine ⟨z,one_pos.trans_le hz,n,lt_of_lt_of_le ?_ (D.scales_up hz _)⟩
  exact (show (1:ℝ) < 2 by norm_num).trans_le
    ((div_le_iff₀ hp).mp (le_max_right _ _))

theorem collapse :
    D.rate = 0 ↔ (∀ M, ¬cyclic (edge (D.chart M).N)) ∧ ¬cyclic D.resetEdge := by
  rw [D.zero,←D.reset_cycle,not_exists]
  simp only [not_and]
  apply and_congr_left'
  apply forall_congr'
  intro M
  rw [←cycles (D.chart M).hn,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h (peak_nn _ _)⟩

end Family
end RenewableSelfRevision.Supply
