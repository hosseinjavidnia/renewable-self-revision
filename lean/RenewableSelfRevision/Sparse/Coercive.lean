import RenewableSelfRevision.Sparse.Minimize

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology

variable {B : ℕ}

theorem edge_lower (hB : 0 < B) (z : ℝ) : 1/2 ≤ rho B z := by
  let j : Site B := ⟨1,by omega⟩
  have ha : matrix B z 0 j = 1/2 := by norm_num [matrix,j]
  have hb : matrix B z j 0 = 1/2 := by norm_num [matrix,j]
  obtain ⟨v,_,hv,_,he,_⟩ := irreducible_vectors (nn B z) (connected z)
  have hh (i k : Site B) : matrix B z i k * v k ≤ rho B z * v i :=
    (single_le_sum (f:=fun a => matrix B z i a * v a) (fun a _ =>
      mul_nonneg (nn _ _ _ _) (hv _).le) (mem_univ k)).trans_eq (congrFun he _)
  rcases le_total (v 0) (v j) with h|h
  · have ht := hh 0 j
    rw [ha] at ht
    exact (mul_le_mul_iff_left₀ (hv 0)).mp ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ht)
  have ht := hh j 0
  rw [hb] at ht
  exact (mul_le_mul_iff_left₀ (hv j)).mp ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ht)

theorem coercive (hB : 0 < B) : Tendsto (objective B) atTop atTop := by
  have hn : (0:ℝ) < B := by positivity
  have ht : Tendsto (fun z : ℝ => z / B) atTop atTop := tendsto_id.atTop_div_const hn
  have hh : Tendsto (fun z : ℝ => cosh (z/B)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun z : ℝ => exp (z/B)/2) ?_
      ((tendsto_exp_atTop.comp ht).atTop_div_const (by norm_num))
    intro z
    rw [cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (by norm_num)
  refine tendsto_atTop_mono (f:=fun z : ℝ => (B:ℝ)^2 *
    (2*log (1/2)+log (cosh (z/B)))) ?_
    (Tendsto.const_mul_atTop (sq_pos_of_pos hn)
      (tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp hh)))
  intro z
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (edge_lower hB z)) (by norm_num)) le_rfl)
    (sq_nonneg _)

end RenewableSelfRevision.Sparse.Residual
