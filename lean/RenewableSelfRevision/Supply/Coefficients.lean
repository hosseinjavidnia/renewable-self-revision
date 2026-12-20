import RenewableSelfRevision.Supply.Binomial

noncomputable section
namespace RenewableSelfRevision.Supply.pole
open Finset PowerSeries Filter Topology
open scoped Classical
variable {k m : ℕ} {a b : ℝ} {f g : ℝ⟦X⟧}

theorem limit (h : pole (k+1) f a) :
    Tendsto (fun n : ℕ => coeff n f / ((n:ℝ)+1)^k) atTop (𝓝 (a/(k.factorial:ℝ))) := by
  let r := fun i => coeff i ((1-X)^(k+1)*f)
  have hh : HasSum r a := h
  have he : a / (k.factorial:ℝ) = ∑' i, r i * (1 / (k.factorial:ℝ)) := by
    rw [tsum_mul_right,hh.tsum_eq,mul_one_div]
  rw [he]
  simp_rw [extract f _ k]
  exact tendsto_tsum_of_dominated_convergence (hh.summable.norm.mul_right (((k:ℝ)+1)^k))
    (fun i => (limit_weight k i).const_mul (r i)) (Eventually.of_forall fun n i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (weight_bound k n i) (norm_nonneg _))

theorem nonnegative (h : pole k f a) (hp : ∀ n, 0 ≤ coeff n f) : 0 ≤ a := by
  cases k with
  | zero =>
    rw [init] at h
    exact h.nonneg hp
  | succ k =>
    have hh := ge_of_tendsto h.limit (Eventually.of_forall fun n =>
      div_nonneg (hp n) (by positivity : 0 ≤ ((n:ℝ)+1)^k))
    simpa using (le_div_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp hh
theorem monotone (h : pole k f a) (l : pole k g b) (hp : ∀ n, coeff n f ≤ coeff n g) :
    a ≤ b := by
  apply sub_nonneg.mp
  apply (l.sub h).nonnegative
  simpa only [map_sub,sub_nonneg]

theorem translated (h : pole (k+1) f a) (m : ℕ) :
    Tendsto (fun n : ℕ => coeff (n+m) f / ((n:ℝ)+1)^k) atTop (𝓝 (a/(k.factorial:ℝ))) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop
  have h1 := (h.limit.comp (tendsto_add_atTop_nat m)).mul
    (((hn.const_div_atTop (m:ℝ)).add_const 1).pow k)
  rw [zero_add,one_pow,mul_one] at h1
  apply h1.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Nat.cast_add]
  rw [show (m:ℝ)/(n+1)+1=(n+(m:ℝ)+1)/(n+1) by field_simp; ring,div_pow]
  field_simp

theorem promoted (h : pole (k+1) f a) (l : pole (k+1) g b)
    (hp : ∀ n, coeff n f ≤ coeff (n+m) g) : a ≤ b := by
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (k.factorial:ℝ))).mp
  exact le_of_tendsto_of_tendsto' h.limit (l.translated m) fun n =>
    div_le_div_of_nonneg_right (hp n) (by positivity)

theorem steady (u : ℕ → ℝ) (hu : Summable (fun n => u n - a)) : pole 1 (mk u) a := by
  let v := fun n => u n - a
  have hv : pole 0 (mk v) (∑' i, v i) := series hu.hasSum
  have he : mk u = mk v + C a * (invOneSubPow ℝ 1).val := by
    ext n
    rw [map_add,coeff_C_mul,coeff_mk,coeff_mk,show (1:ℕ)=0+1 by rfl,
      invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]
    simp [v]
  have hi : pole 1 (invOneSubPow ℝ 1).val 1 := by
    rw [pole,←invOneSubPow_inv_eq_one_sub_pow,Units.inv_val]
    exact init.mp one
  rw [he]
  simpa using hv.higher.add (hi.scale a)

end RenewableSelfRevision.Supply.pole
