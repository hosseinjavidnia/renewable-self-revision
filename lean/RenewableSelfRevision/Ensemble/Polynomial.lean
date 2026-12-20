import RenewableSelfRevision.Ensemble.Wear
import RenewableSelfRevision.Supply.Broken

open Real Set Finset Filter Topology
open RenewableSelfRevision.Supply
noncomputable section
namespace RenewableSelfRevision.Ensemble

theorem poly_tilt (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => (1+(n:ℝ))^k*r^n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun i => by positivity) _
    (show Tendsto (fun i : ℕ => 2^k*((i:ℝ)^k*r^i)) atTop (𝓝 0) by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').const_mul ((2:ℝ)^k))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [←mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) _) (pow_nonneg hr n)

theorem power_gap (k : ℕ) {r s : ℝ} (hr : 0 ≤ r) (h : r < s) {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * (1+(n:ℝ))^k * r^n < c*s^n := by
  have hs := hr.trans_lt h
  have hl := (poly_tilt k (div_nonneg hr hs.le) ((div_lt_one hs).mpr h)).const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const hc] with n hn
  rwa [div_pow,←mul_div_assoc,←mul_div_assoc,div_lt_iff₀ (pow_pos hs _),←mul_assoc] at hn

theorem power_shift (k : ℕ) {r s : ℝ} (hr : 0 ≤ r) (h : r < s) {C : ℝ} :
    ∃ B > (0:ℝ), ∀ n : ℕ, C * (1+(n:ℝ))^k * r^n ≤ B*s^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (power_gap k hr h (C:=C) one_pos)
  obtain ⟨b,hb,hb'⟩ := Sparse.finite_ratio
    (fun i : Fin N => C*(1+(i.val:ℝ))^k*r^i.val)
    (fun i => pow_pos (hr.trans_lt h) i.val)
  refine ⟨max 1 b,lt_max_of_lt_left one_pos,fun n => ?_⟩
  have he := (pow_pos (hr.trans_lt h) n).le
  rcases le_or_gt N n with nh|nh
  · exact (hN n nh).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) he)
  exact (hb' ⟨n,nh⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..) he)

namespace Wear
variable {f : ℕ → ℝ} {χ b r C : ℝ} {k : ℕ}

theorem pointwise (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (hC : 0 < C) (hr : 0 ≤ r)
    (h : ∀ i, f i ≤ C * (1+(i:ℝ))^k * r^i) (n : ℕ) :
    mass χ b f n ≤ C*(1+(n:ℝ))^k*main χ b r n := by
  rw [←exact]
  have he (i : ℕ) (hi : i ≤ n) : f i ≤ C*(1+(n:ℝ))^k*r^i := by
    refine (h i).trans ?_
    gcongr
  rw [mass,mass,losses,losses]
  have hp := sub_nonneg.mpr hχ.2
  have ht := hχ.1
  gcongr with i hi
  · exact he _ le_rfl
  exact he _ (mem_range.mp hi)

theorem polynomial_above (hχ : χ ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (hr : 0 < r)
    (hh : b < χ*r) (hf : powerBounds f r k) :
    powerBounds (mass χ b f) (χ*r) k := by
  have hp := hf.pos hr
  obtain ⟨c,C,hc,hC,h⟩ := hf
  let A := 1+(1-χ)*r/(χ*r-b)
  have he : 0 < A := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hχ.2) hr.le) (sub_pos.mpr hh).le)
  refine ⟨c,C*A,hc,mul_pos hC he,fun n => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (intact hχ hb.le (fun i => (hp i).le) n)
    rw [mul_pow,mul_left_comm]
    have ht := mul_le_mul_of_nonneg_left (h n).1 (pow_nonneg hχ.1 n)
    linarith
  refine (pointwise hχ hb.le hC hr.le (fun i => (h i).2) n).trans ?_
  have hu := mul_le_mul_of_nonneg_left (above hχ hb.le hr.le hh n).2
    (show 0 ≤ C*(1+(n:ℝ))^k by positivity)
  unfold A
  linarith
end Wear
end RenewableSelfRevision.Ensemble
