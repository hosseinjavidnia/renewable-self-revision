import RenewableSelfRevision.Supply.External

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Matrix Sparse
open scoped Classical
variable {S E : Type} [Fintype E] [Fintype S] (D : Drive S E) {M : ℕ}

theorem no_flush (M : ℕ) (h : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    (D.flush M 0 h).matrix = D.dry M := by simp [Reset.matrix,flush]

theorem slice_draw (M k : ℕ) (i j : S) :
    D.slice M k i j = D.draw 0 k i (fun w z => D.pay k (funded M 0 w)*dirac z j) := by
  have hh := D.expansion (δ:=0) ⟨le_rfl,one_pos.le⟩ M k (clear M i) (fun s => dirac s j)
  rw [D.no_flush] at hh
  exact (D.slice_apply ..).trans hh

theorem slice_stable (k M : ℕ) (hm : k ≤ M) : D.slice M k = D.slice k k := by
  ext i j
  rw [slice_draw,slice_draw]
  apply le_antisymm
  all_goals
    apply D.draw_le ⟨le_rfl,one_pos.le⟩
    intro w hw z
    rw [funded_stable (M:=M) (B:=k) (by omega) (by omega)]
    
theorem slice_order (M k : ℕ) (i j : S) : D.slice M k i j ≤ D.slice k k i j := by
  rcases le_total M k with hm|hm
  · rw [slice_draw,slice_draw]
    exact D.draw_le ⟨le_rfl,one_pos.le⟩ _ fun w _ z =>
      mul_le_mul_of_nonneg_right (D.pay_mono _ (funded_mono hm le_rfl _)) (dirac_nn _ _)
  rw [D.slice_stable k M hm]

variable {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)

def family : Family S where
  S := Site S
  chart M := D.flush M δ hd
  kernel k := (δ*(1-δ)^k) • D.slice (k+1) (k+1)
  below M k i j := by
    rw [D.first_flush]
    exact mul_le_mul_of_nonneg_left (D.slice_order ..)
      (mul_nonneg hd.1 (pow_nonneg (sub_nonneg.mpr hd.2) _))
  fit k := by
    filter_upwards [eventually_ge_atTop (k+1)] with M hM
    rw [D.first_flush,D.slice_stable _ _ hM]
  bound := D.flush_sub hd

theorem dry_part (o : S) : (D.family hd).d₀ = (1-δ)*D.menu.zeroCost o 0 := by
  have h (M) : (D.family hd).quiet M = (1-δ)*rho (D.dry M) :=
    scales (D.dry_nn M) (sub_nonneg.mpr hd.2)
  have hh := sub_nonneg.mpr hd.2
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun M => ?_)
    rw [h]
    exact mul_le_mul_of_nonneg_left (D.dry_bound o M) hh
  rcases hh.eq_or_lt with he|hp
  · rw [←he,zero_mul]; exact (D.family hd).d₀_nn
  apply (le_div_iff₀' hp).mp
  apply (D.dry_formula o).2
  exact Set.forall_mem_range.mpr fun M =>
    (le_div_iff₀' hp).mpr ((h M).symm.trans_le ((D.family hd).quiet_le M))

theorem trial_eq (z : ℝ) (n : ℕ) :
    (D.family hd).trial z n = ∑ k ∈ range n, (z^(k+1)*δ*(1-δ)^k) • D.slice (k+1) (k+1) := by
  simp only [Family.trial,family,smul_smul,mul_assoc]

theorem reset_formula (o : S) :
    sSup (Set.range fun M => rho (D.flush M δ hd).matrix) =
      max ((1-δ)*D.menu.zeroCost o 0)
        (sSup (insert 0 {t : ℝ | 0 < t ∧ ∃ n, 1 < rho (∑ k ∈ range n,
          ((t⁻¹)^(k+1)*δ*(1-δ)^k) • D.slice (k+1) (k+1))})) := by
  have hh := (D.family hd).formula
  simp only [Family.d₁,Family.tests,Family.passes,D.trial_eq,D.dry_part hd o] at hh
  exact hh

end RenewableSelfRevision.Supply.Drive
