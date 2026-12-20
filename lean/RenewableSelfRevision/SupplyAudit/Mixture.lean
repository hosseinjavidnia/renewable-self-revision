import RenewableSelfRevision.Supply.Modulated

noncomputable section
namespace RenewableSelfRevision.Supply.Drive
open Finset Filter Real Topology Sparse
open scoped Classical
variable {I : Type} [Fintype I] [Nonempty I] {w r : I → ℝ} {a : I → ℕ → ℝ}

theorem mixed_start (hw : ∀ i, 0 < w i) (ha : ∀ i n, 0 ≤ a i n)
    (ht : ∀ i, Tendsto (fun n : ℕ => a i n ^ (1/(n:ℝ))) atTop (𝓝 (r i)))
    (i : I) (hi : ∀ j, r j ≤ r i) :
    Tendsto (fun n : ℕ => (∑ j, w j * a j n) ^ (1/(n:ℝ))) atTop (𝓝 (r i)) := by
  let C := ∑ j, w j
  have hc : 0 < C := sum_pos (fun j _ => hw j) univ_nonempty
  have hp (c : ℝ) (h : 0 < c) : Tendsto (fun n : ℕ => c^(1/(n:ℝ))) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=c)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl h.ne')
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun y hy => ?_⟩
  · have hh := (hp (w i) (hw i)).mul (ht i)
    rw [one_mul] at hh
    filter_upwards [hh.eventually (lt_mem_nhds hx)] with n hn
    rw [←Real.mul_rpow (hw i).le (ha i n)] at hn
    exact hn.trans_le (Real.rpow_le_rpow (mul_nonneg (hw i).le (ha i n))
      (single_le_sum (f:=fun j => w j*a j n)
        (fun j _ => mul_nonneg (hw j).le (ha j n)) (mem_univ i)) (by positivity))
  have hh (j : I) : ∀ᶠ n : ℕ in atTop, C^(1/(n:ℝ)) * a j n ^ (1/(n:ℝ)) < y := by
    have hu := (hp C hc).mul (ht j)
    rw [one_mul] at hu
    exact hu.eventually_lt_const ((hi j).trans_lt hy)
  filter_upwards [eventually_all.mpr hh] with n hn
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => a j n) univ_nonempty
  have he : (∑ j, w j * a j n) ≤ C*a k n := by
    rw [show C = ∑ j, w j from rfl,sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (hw j).le
  refine lt_of_le_of_lt (Real.rpow_le_rpow
    (sum_nonneg fun j _ => mul_nonneg (hw j).le (ha j n)) he (by positivity)) ?_
  rw [Real.mul_rpow hc.le (ha k n)]
  exact hn k

end RenewableSelfRevision.Supply.Drive
