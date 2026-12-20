import RenewableSelfRevision.Triangle.Ordered
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace RenewableSelfRevision.Triangle
open Filter Real Topology

theorem angle_zero {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n:ℝ)+a)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right ha) tendsto_natCast_atTop_atTop)

theorem sinc_product (x : ℝ) : sinc x * x = sin x := by
  by_cases h : x = 0
  · simp [h]
  · rw [sinc_of_ne_zero h,div_mul_cancel₀ _ h]

theorem cosine_defect (x : ℝ) : 1 - cos x = 2 * sin (x/2)^2 := by
  conv_lhs => rhs; arg 1; rw [show x = 2 * (x / 2) by ring]
  rw [cos_two_mul]
  linarith [sin_sq_add_cos_sq (x/2)]

theorem cosine_scale {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (1 - cos (c / ((n:ℝ)+a)))) atTop (𝓝 (c^2/2)) := by
  have ht := (continuous_sinc.tendsto _).comp ((angle_zero ha c).div_const 2)
  simp only [zero_div,sinc_zero,Function.comp_def] at ht
  have hs := (ht.mul ((tendsto_natCast_div_add_atTop a).mul_const (c/2))).pow 2
  have hh := hs.const_mul 2
  rw [show (2:ℝ) * (1*(1*(c/2)))^2 = c^2/2 by ring] at hh
  refine hh.congr fun n => ?_
  rw [cosine_defect, ← sinc_product]
  ring

theorem limiting_cos {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Tendsto (fun n : ℕ => cos (c / ((n:ℝ)+a))) atTop (𝓝 1) := by
  simpa only [cos_zero, Function.comp_def] using (continuous_cos.tendsto _).comp (angle_zero ha c)

theorem logarithm_scale {r : ℕ → ℝ} {a : ℝ}
    (hp : ∀ᶠ n in atTop, 0 < r n) (h : Tendsto r atTop (𝓝 1))
    (hlim : Tendsto (fun n : ℕ => (n:ℝ)^2 * (1-r n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (-log (r n))) atTop (𝓝 a) := by
  have hi := hlim.div h one_ne_zero
  rw [div_one] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hi ?_ ?_
  · filter_upwards [hp] with n hn
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hn]) (sq_nonneg _)
  · filter_upwards [hp] with n hn
    dsimp
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← log_inv, sub_div, one_div,div_self hn.ne']
    exact log_le_sub_one_of_pos (inv_pos.mpr hn)

theorem scaled_A :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (-log (factorA n))) atTop (𝓝 (5*π^2/4)) := by
  have h3 : (0:ℝ) ≤ 3 := by norm_num
  have e (n : ℕ) : 2 * u n = (2*π)/((n:ℝ)+3) := by unfold u; ring
  apply logarithm_scale ((eventually_gt_atTop 0).mono fun _ h => factorA_pos h)
  · have h := ((limiting_cos h3 π).add (limiting_cos h3 (2*π))).div_const 2
    norm_num at h
    exact h.congr fun n => by rw [factorA,e,u]
  · have h := ((cosine_scale h3 π).add (cosine_scale h3 (2*π))).div_const 2
    rw [show (π^2/2 + (2*π)^2/2)/2 = 5*π^2/4 by ring] at h
    exact h.congr fun n => by rw [factorA,e,u]; ring

theorem scaled_B :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (-log (factorB n))) atTop (𝓝 (π^2/4)) := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have e (n : ℕ) : 2 * k n = π/((n:ℝ)+2) := by unfold k; field_simp
  apply logarithm_scale (Eventually.of_forall factorB_pos)
  · have h := ((limiting_cos h2 π).const_add 1).div_const 2
    norm_num at h
    exact h.congr fun n => by rw [factorB,e]
  · have h := (cosine_scale h2 π).div_const 2
    rw [show π^2/2/2 = π^2/4 by ring] at h
    exact h.congr fun n => by rw [factorB,e]; ring

theorem fivefold :
    Tendsto (fun b : ℕ => (-log (factorA b))/(-log (factorB b))) atTop (𝓝 5) := by
  have hp : π^2/4 ≠ 0 := by positivity
  have h := scaled_A.div scaled_B hp
  rw [show (5*π^2/4)/(π^2/4) = 5 by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  exact mul_div_mul_left _ _ (by positivity : (b:ℝ)^2 ≠ 0)

/-- The finite physical event and both ordered asymptotic statements. -/
theorem triangle :
    (∀ b : ℕ, 0 < b →
      (∀ n, 0 < mass (live b full n) n) ∧
      Tendsto (fun n => rate (live b full n) n) atTop (𝓝 (log (factorB b))) ∧
      CurrentLimit b false (factorA b) ∧ CurrentLimit b true (factorB b) ∧
      factorB b = cos (π / (2*((b:ℝ)+2)))^2 ∧
      factorA b = (cos (π / ((b:ℝ)+3)) + cos (2 * (π / ((b:ℝ)+3)))) / 2) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (-log (factorA n))) atTop (𝓝 (5*π^2/4)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (-log (factorB n))) atTop (𝓝 (π^2/4)) ∧
    Tendsto (fun b : ℕ => (-log (factorA b))/(-log (factorB b))) atTop (𝓝 5) :=
  ⟨fun b hb => ⟨(live_rate b).1,(live_rate b).2,current_first hb,current_second hb,
    factorB_cos b,rfl⟩,scaled_A,scaled_B,fivefold⟩

end RenewableSelfRevision.Triangle
