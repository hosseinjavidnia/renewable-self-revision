import RenewableSelfRevision.Sparse.Tridiagonal

noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology
variable {B : ℕ} {k : ℝ}

theorem lengths (hk : k ∈ domain B) :
    ((B:ℝ)+1)*k ∈ Ioo 0 π ∧ ((B:ℝ)+2)*k ∈ Ioo 0 π ∧ k ∈ Ioo 0 (π/2) := by
  have hp := hk.1
  have ht := (lt_div_iff₀ (by positivity)).mp hk.2
  exact ⟨⟨by positivity,by nlinarith⟩,⟨by positivity,by nlinarith⟩,
    ⟨hp,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) hp.le]⟩⟩

theorem cosine_pos (hk : k ∈ domain B) : 0 < cos k :=
  cos_pos_of_mem_Ioo ⟨by linarith [hk.1,pi_pos],(lengths hk).2.2.2⟩

theorem mode_pos (hk : k ∈ domain B) (i : Site B) : 0 < mode B k i := by
  have hi : (i.val:ℝ) < B+1 := by exact_mod_cast i.isLt
  have hp := hk.1
  exact sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr hi) hp)
    ((mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hp.le).trans_lt
      (lengths hk).1.2)

theorem ratio_pos (hk : k ∈ domain B) : 0 < ratio B k :=
  div_pos (sin_pos_of_pos_of_lt_pi (lengths hk).2.1.1 (lengths hk).2.1.2)
    (sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2)

theorem diagonal_eq (hB : 0 < B) (hk : k ∈ domain B) :
    exp (-weight B k / B) = ratio B k := by
  rw [weight,neg_mul,neg_neg,mul_div_cancel_left₀ _ (by positivity),exp_log (ratio_pos hk)]

theorem mode_row (z : ℝ) (hz : exp (-z/B) = ratio B k) (hk : k ∈ domain B) :
    matrix B z *ᵥ mode B k = cos k • mode B k := by
  funext i
  rw [row,Pi.smul_apply,smul_eq_mul,hz]
  let a := ((B:ℝ)+1-i.val)*k
  have h1 : (if hi : i.val < B then mode B k ⟨i.val+1,by omega⟩ else 0) = sin (a-k) := by
    split
    · simp [mode,a]
      congr 1
      ring
    next hi =>
      simp only [a,show i.val = B by omega,add_sub_cancel_left,one_mul,sub_self,sin_zero]
  have h2 : (if hi : 0 < i.val then mode B k ⟨i.val-1,by omega⟩ else
      ratio B k * mode B k 0) = sin (a+k) := by
    split
    next hi =>
      simp only [mode,a,Nat.cast_sub hi,Nat.cast_one]
      congr 1
      ring
    next hi =>
      have hh := sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2
      simp only [mode,ratio,a,show i.val = 0 by omega,Fin.val_zero,Nat.cast_zero,sub_zero,
        div_mul_cancel₀ _ hh.ne']
      congr 1
      ring
  rw [h1,h2,show mode B k i = sin a from rfl,sin_add,sin_sub]
  ring

theorem rho_eq (hB : 0 < B) (hk : k ∈ domain B) : rho B (weight B k) = cos k :=
  positive_radius (nn _ _) (cosine_pos hk).le (mode_pos hk)
    (mode_row _ (diagonal_eq hB hk) hk)

def speed (B : ℕ) (k : ℝ) :=
  (Robin.beta (((B:ℝ)+2)*k) - Robin.beta (((B:ℝ)+1)*k)) / k

theorem speed_pos (hk : k ∈ domain B) : 0 < speed B k :=
  div_pos (sub_pos.mpr (Robin.beta_mono (lengths hk).1 (lengths hk).2.1
    (by nlinarith [hk.1]))) hk.1

theorem weight_deriv (hk : k ∈ domain B) :
    HasDerivAt (weight B) ((B:ℝ)*speed B k) k := by
  have hp := hk.1
  have h1 := sin_pos_of_pos_of_lt_pi (lengths hk).1.1 (lengths hk).1.2
  have h2 := sin_pos_of_pos_of_lt_pi (lengths hk).2.1.1 (lengths hk).2.1.2
  have d := hasDerivAt_id' k
  have h := ((((d.const_mul ((B:ℝ)+2)).sin.log h2.ne').sub
    ((d.const_mul ((B:ℝ)+1)).sin.log h1.ne')).const_mul (-(B:ℝ)))
  have he : weight B =ᶠ[𝓝 k] (fun u => -(B:ℝ)*(log (sin (((B:ℝ)+2)*u)) -
      log (sin (((B:ℝ)+1)*u)))) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    have hh := lengths (B:=B) ht
    rw [weight,ratio,log_div (sin_pos_of_pos_of_lt_pi hh.2.1.1 hh.2.1.2).ne'
      (sin_pos_of_pos_of_lt_pi hh.1.1 hh.1.2).ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  convert h using 1
  simp only [speed,Robin.beta]
  field_simp
  ring

theorem weight_mono (hB : 0 < B) : StrictMonoOn (weight B) (domain B) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hk =>
    (weight_deriv hk).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro k hk
  rw [(weight_deriv (B:=B) hk).deriv]
  exact mul_pos (by positivity) (speed_pos hk)

end RenewableSelfRevision.Sparse.Residual
