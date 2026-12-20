import RenewableSelfRevision.Ensemble.Funded

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {b u q v r : ℝ} {M n j k : ℕ}

theorem scalar_nn (L : Law b u q v) (M h n : ℕ) :
    0 ≤ Supply.scalar b u q v M h n := (safe_nn L M h n).trans (safe_le L M h n)

theorem final_part (L : Law b u q v) :
    ∃ c r : ℝ, 0 < c ∧ b < r ∧ ∀ M : ℕ, 1 ≤ M → ∀ n j : ℕ,
    c*r^j * Supply.scalar b u q v M M n ≤ Supply.scalar b u q v M M (n+j) := by
  obtain ⟨c,_,hc,_,h⟩ := scalar_power L.hb L.hu L.hq (L.hb.trans L.hv) 1
  refine ⟨_,_,hc,(stock_gap L.hb L.hu L.hq L.hv one_pos).1,fun M hM n j => ?_⟩
  let i : Bin M := ⟨M,by omega⟩
  let K := stock b u q v M
  let R := rho (stock b u q v 1)
  have he : (c*R^j) • (1:Bin M → ℝ) ≤ K^j *ᵥ 1 := by
    intro x
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    rw [←stock_eq]
    exact (h 0 (by decide) j).1.trans (scalar_mono L hM (Nat.zero_le _) j)
  have hh := monotone_vec (pow_nn (stock_nn L.hb L.hu L.hq (L.hb.trans L.hv) M) n) he i
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,mulVec_mulVec,←pow_add] at hh
  simpa only [←stock_eq,i] using hh

theorem tails (L : Law b u q v) :
    ∃ A > (0:ℝ), ∀ M : ℕ, 1 ≤ M → ∀ n, Supply.exits b
      (Supply.scalar b u q v M M) n ≤ A * Supply.scalar b u q v M M n := by
  obtain ⟨c,r,hc,hr,h⟩ := final_part L
  have hp := L.hb.trans hr
  have hb := L.hb
  have hm := sub_pos.mpr hr
  have hg := hasSum_geometric_of_lt_one (div_pos hb hp).le ((div_lt_one hp).mpr hr)
  refine ⟨1/(c*(r-b)),by positivity,fun M hM n => ?_⟩
  let F := Supply.scalar b u q v M M
  have h₀ : 0 ≤ F n := scalar_nn L _ _ _
  calc
    _ ≤ F n/(c*r)* ∑ j ∈ range n, (b/r)^j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have ht := h M hM (n-1-j) (j+1)
      have := mem_range.mp hj
      rw [show n-1-j+(j+1)=n by omega,pow_succ] at ht
      rw [div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ht (pow_pos hb j).le)
    _ ≤ F n/(c*r)*(1-b/r)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun j _ => (pow_pos (div_pos hb hp) j).le)
        hg) (by positivity)
    _ = _ := by unfold F; field_simp

theorem floor (L : Law b u q v) (hd : demand b u v ≤ q) (hr : r < ideal b u v) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∃ c s : ℝ, 0 < c ∧ r < s ∧ 0 < s ∧
      ∀ M ≥ M₀, ∀ h ≥ 1, ∀ n : ℕ, c*s^n ≤ safe b u q v M h n := by
  rcases hd.eq_or_lt with he|he
  · obtain ⟨M,⟨hm,hM⟩,h⟩ := (((eventually_gt_atTop (0:ℕ)).and
      ((mode_limit b u q v (π/2)).eventually_const_lt hr)).and (critical_lower L he.symm)).exists
    exact ⟨M,hm,1/((M:ℝ)+1),_,by positivity,hM,h.1,fun i hi j hj n =>
      (h.2.2 n).2.trans (safe_mono L hi hj n)⟩
  have ht := (ratio_ok L he).1
  have hu := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul
    (birth b u q)).const_sub (ideal b u v)
  rw [mul_zero,sub_zero] at hu
  obtain ⟨M,hm,hM,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hu.eventually_const_lt hr).and (drift_lower L he))).exists
  exact ⟨M,hm,_,_,sub_pos.mpr ht.2,hM,h.1,fun i hi j hj n =>
    (h.2.2 1 one_pos hm n).trans (safe_mono L hi hj n)⟩

end RenewableSelfRevision.Ensemble.Profiles
