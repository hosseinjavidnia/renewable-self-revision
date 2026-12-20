import RenewableSelfRevision.Ensemble.Polynomial

open Real Set Finset Filter Topology
open RenewableSelfRevision.Supply
noncomputable section
namespace RenewableSelfRevision.Ensemble.Wear

theorem batch (k n : ℕ) (hn : 0 < n) :
    1/(4*2^k)*(1+(n:ℝ))^(k+1) ≤ ∑ t ∈ range n, (1+((t+1:ℕ):ℝ))^k := by
  let I := Finset.Ico (n/2) n
  have he : (1+(n:ℝ))/4 ≤ I.card := by
    rw [show I.card = n-n/2 from Nat.card_Ico _ _]
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 1+n ≤ (n-n/2)*4 by omega)
  calc
    _ = (1+(n:ℝ))/4 * ((1+(n:ℝ))/2)^k := by
      rw [div_pow,pow_succ];ring
    _ ≤ (I.card:ℝ)*((1+(n:ℝ))/2)^k := mul_le_mul_of_nonneg_right he (by positivity)
    _ = ∑ _t ∈ I, ((1+(n:ℝ))/2)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ I, (1+((t+1:ℕ):ℝ))^k := by
      refine sum_le_sum fun t ht => pow_le_pow_left₀ (by positivity) ?_ k
      have hh := (mem_Ico.mp ht).1
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show 1+n ≤ (1+(t+1))*2 by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ ht => mem_range.mpr (mem_Ico.mp ht).2)
      (fun _ _ _ => by positivity)

variable {f : ℕ → ℝ} {χ b r C : ℝ} {k : ℕ}

theorem floor (hχ : χ ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < r)
    (hb : 0 < b) (hh : χ*r=b) {c : ℝ} (hc : 0 < c)
    (h : ∀ i : ℕ, c * (1+(i:ℝ))^k * r^i ≤ f i) {n : ℕ} (hn : 0 < n) :
    (1-χ)*c/χ*(1/(4*2^k))*comparisonTerm (k+1) b n ≤ mass χ b f n := by
  have hχ' := hχ.1
  have hχ'' := sub_pos.mpr hχ.2
  have ht := (mul_pos (pow_pos hχ' n)
    ((show 0 < c*(1+(n:ℝ))^k*r^n by positivity).trans_le (h n))).le
  unfold mass
  refine le_add_of_nonneg_of_le ht ?_
  rw [losses,comparisonTerm]
  have he := mul_le_mul_of_nonneg_left (batch k n hn)
    (show 0 ≤ (1-χ)*c/χ*b^n by positivity)
  refine (le_trans (le_of_eq (by ring)) he).trans ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro t hi
  have hh' := mem_range.mp hi
  have hx : b^n = (χ*r)^(t+1)*b^(n-1-t) := by
    rw [hh,←pow_add,show t+1+(n-1-t)=n by omega]
  rw [hx,mul_pow,pow_succ χ]
  have hy := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h (t+1))
      (pow_nonneg hχ'.le t)) (pow_nonneg hb.le (n-1-t))) hχ''.le
  apply le_trans _ hy
  field_simp
  exact le_rfl

theorem polynomial_equal (hχ : χ ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < b) (hr : 0 < r)
    (hh : χ*r=b) (hf : powerBounds f r k) :
    powerBounds (mass χ b f) b (k+1) := by
  have ht := hf.pos hr
  have hχ' := hχ.1
  have hχ'' := sub_pos.mpr hχ.2
  have he := Ioo_subset_Icc_self hχ
  apply include_early hb (fun n => (mul_pos (pow_pos hχ' n) (ht n)).trans_le
    (intact he hb.le (fun i => (ht i).le) n))
  obtain ⟨c,C,hc,hC,h⟩ := hf
  refine ⟨(1-χ)*c/χ*(1/(4*2^k)),C*(1+(1-χ)*r/b),by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨floor hχ hr hb hh hc (fun i => (h i).1) hn,
    (pointwise he hb.le hC hr.le (fun i => (h i).2) n).trans ?_⟩
  rw [at_balance hb hh,comparisonTerm,pow_succ]
  let a := (1-χ)*r/b
  have h₁ : 0 ≤ a := by unfold a;positivity
  have h₂ : 1+a*n ≤ (1+a)*(1+n) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (pow_nonneg hb.le n)) (show 0 ≤ C*(1+(n:ℝ))^k by positivity)).trans_eq (by unfold a;ring)
end RenewableSelfRevision.Ensemble.Wear
