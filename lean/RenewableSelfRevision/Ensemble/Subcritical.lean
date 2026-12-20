import RenewableSelfRevision.Ensemble.Polynomial

open Real Set Finset Filter Topology
open RenewableSelfRevision.Supply
noncomputable section
namespace RenewableSelfRevision.Ensemble.Wear
variable {f : ℕ → ℝ} {χ b r C : ℝ} {k : ℕ}

theorem polynomial_below (hχ : χ ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < b) (hr : 0 < r)
    (hh : χ*r < b) (hf : powerBounds f r k) :
    powerBounds (mass χ b f) b 0 := by
  have ht := hf.pos hr
  have hχ' := hχ.1
  have hχ'' := sub_pos.mpr hχ.2
  have he := Ioo_subset_Icc_self hχ
  apply include_early hb (fun n => (mul_pos (pow_pos hχ' n) (ht n)).trans_le
    (intact he hb.le (fun i => (ht i).le) n))
  obtain ⟨c,C,hc,hC,h⟩ := hf
  obtain ⟨s,hs,hs'⟩ := exists_between ((lt_div_iff₀' hχ').mpr hh)
  obtain ⟨B,hB,hb'⟩ := power_shift k hr.le hs (C:=C)
  have he' := (lt_div_iff₀' hχ').mp hs'
  have hu := sub_pos.mpr he'
  have hl := hr.trans hs
  refine ⟨c*((1-χ)*r/b), B*(1+(1-χ)*s/(b-χ*s)),by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ (i : ℕ) : c*r^i ≤ f i :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le (one_le_pow₀ (by simp : (1:ℝ) ≤ 1+i))) (pow_pos hr i).le)
      (h i).1
  have h₂ (i : ℕ) := (h i).2.trans (hb' i)
  have hx := mono he hb.le h₁ n
  have hy := mono he hb.le h₂ n
  rw [exact] at hx hy
  rw [comparisonTerm,pow_zero,one_mul,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (residual he hb hr.le hn) hc.le).trans hx,
    hy.trans (mul_le_mul_of_nonneg_left (below he hl.le he' _) hB.le)⟩

def late (f : ℕ → ℝ) (m t : ℕ) := if m ≤ t then f t else 0

theorem delayed {s : ℝ} (hχ : 0 < χ) (hs : s ∈ Set.Ioo χ 1)
    (hb : 0 < b) (hf : ∀ i, 0 ≤ f i) {n m : ℕ} (hm : 0 < m) :
    mass χ b (late f m) n ≤ ((χ/s)^(m-1)/(1-s))*mass s b f n := by
  have hs' := hχ.trans hs.1
  have hq := sub_pos.mpr hs.2
  have hr := div_pos hχ hs'
  have h₁ := (div_lt_one hs').mpr hs.1
  have h₀ (t : ℕ) (ht : m-1 ≤ t) :
      χ^t ≤ (χ/s)^(m-1)*s^t := by
    rw [←div_le_iff₀ (pow_pos hs' _),←div_pow]
    exact pow_le_pow_of_le_one hr.le h₁.le ht
  rw [mass,mass,losses,losses,mul_add,←mul_assoc _ (1-s),div_mul_cancel₀ _ hq.ne']
  apply add_le_add
  · rw [late]
    split
    · have he := h₀ n (by omega)
      rw [←mul_assoc,div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (he.trans (le_div_self (by positivity)
        hq (sub_le_self _ hs'.le))) (hf _)
    · rw [mul_zero]
      exact mul_nonneg (div_nonneg (pow_nonneg hr.le _) hq.le) (mul_nonneg (pow_pos hs' _).le (hf _))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro t _
  rw [late]
  split
  · have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h₀ t (by omega)) (hf (t+1))) (pow_pos hb (n-1-t)).le
    exact (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (pow_pos hχ _).le (hf _))
      (pow_pos hb _).le) (sub_le_self _ hχ.le)).trans (he.trans_eq (by ring))
  simp only [mul_zero,zero_mul]
  exact mul_nonneg (pow_nonneg hr.le _) (mul_nonneg (mul_nonneg
    (pow_nonneg hs'.le _) (hf _)) (pow_nonneg hb.le _))

/-- Any event with at least m compulsory powered turns is impossible
before m services. Use this estimate at m = ceiling(fraction*n), with
one possible break after the m-th service. -/
theorem suppression (hχ : χ ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < b) (hr : 0 < r)
    (hh : χ*r < b) (hf : powerBounds f r k) :
    ∃ C > (0:ℝ), ∃ z ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ∀ m : ℕ, 0 < m →
      mass χ b (late f m) n ≤ C*z^(m-1)*mass χ b f n := by
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hχ.2 ((lt_div_iff₀ hr).mpr hh))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
  have ht := hχ.1.trans hs
  have hp := sub_pos.mpr h₁
  obtain ⟨_,A,_,hA,h⟩ := polynomial_below ⟨ht,h₁⟩ hb hr ((lt_div_iff₀ hr).mp h₂) hf
  obtain ⟨c,_,hc,_,h'⟩ := polynomial_below hχ hb hr hh hf
  have hz := div_pos hχ.1 ht
  refine ⟨A/c/(1-s),by positivity,χ/s,⟨hz,(div_lt_one ht).mpr hs⟩,fun n m hm => ?_⟩
  apply le_trans (delayed hχ.1 ⟨hs,h₁⟩ hb (fun i => (hf.pos hr i).le) hm)
  have he := (h n).2
  have he' := (h' n).1
  simp only [pow_zero,mul_one] at he he'
  have hl : mass s b f n ≤ A/c*mass χ b f n := he.trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left he' hA.le])
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)
end RenewableSelfRevision.Ensemble.Wear
