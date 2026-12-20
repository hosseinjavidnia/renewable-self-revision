import RenewableSelfRevision.Supply.Pole

noncomputable section
namespace RenewableSelfRevision.Supply.pole
open Finset PowerSeries Filter Topology
open scoped Classical

def weight (k n i : ℕ) : ℝ :=
  if i ≤ n then (Nat.choose (k+(n-i)) k : ℝ) / ((n:ℝ)+1)^k else 0

theorem limit_weight (k i : ℕ) :
    Tendsto (fun n => weight k n i) atTop (𝓝 (1 / (k.factorial:ℝ))) := by
  induction k with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    simp [weight,hn]
  | succ k ih =>
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop
    have hh := (ih.mul ((hn.const_div_atTop ((k:ℝ)-i)).add_const 1)).div_const ((k:ℝ)+1)
    rw [zero_add,mul_one,div_div] at hh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm]
    apply hh.congr'
    filter_upwards [eventually_ge_atTop i] with n h
    have he := Nat.succ_mul_choose_eq (k+(n-i)) k
    rw [show (k+(n-i)).succ = k.succ + (n-i) by omega] at he
    have he' : ((k:ℝ)+1+(n-i : ℕ)) * Nat.choose (k+(n-i)) k =
        (Nat.choose (k.succ+(n-i)) k.succ:ℝ) * ((k:ℝ)+1) := by exact_mod_cast he
    rw [Nat.cast_sub h] at he'
    simp only [weight,if_pos h,pow_succ]
    field_simp
    linarith

theorem weight_bound (k n i : ℕ) : ‖weight k n i‖ ≤ ((k:ℝ)+1)^k := by
  unfold weight
  rw [Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),←mul_pow]
    have h := Nat.choose_le_pow (k+(n-i)) k
    have hh : ((n-i:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
    refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr h) ?_
    rw [Nat.cast_pow,Nat.cast_add]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  · simp; positivity

theorem extract (f : ℝ⟦X⟧) (n k : ℕ) :
    (coeff n f)/((n:ℝ)+1)^k =
      ∑' i, coeff i ((1-X)^(k+1)*f) * weight k n i := by
  let g := (1-X)^(k+1)*f
  have he : f = g * (invOneSubPow ℝ (k+1)).val := by
    unfold g
    rw [mul_comm _ f,mul_assoc,←invOneSubPow_inv_eq_one_sub_pow,Units.inv_val,mul_one]
  conv_lhs => rw [he,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_div]
  rw [tsum_eq_sum (s:=range n.succ)]
  · refine sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [coeff_mk,weight,if_pos h,g,mul_div_assoc]
  intro i hi
  simp only [mem_range,Nat.lt_succ_iff] at hi
  simp [weight,hi]

end RenewableSelfRevision.Supply.pole
