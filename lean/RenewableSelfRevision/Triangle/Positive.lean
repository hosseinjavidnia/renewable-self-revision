import RenewableSelfRevision.Triangle.Plane

noncomputable section
namespace RenewableSelfRevision.Triangle
open Real

theorem u_pos (b : ℕ) : 0 < u b := by unfold u; positivity
theorem k_pos (b : ℕ) : 0 < k b := by unfold k; positivity

theorem level_u (b : ℕ) : u b * ((b:ℝ)+3) = π := by
  exact div_mul_cancel₀ _ (by positivity : (b:ℝ)+3 ≠ 0)

theorem level_k (b : ℕ) : k b * ((b:ℝ)+2) = π/2 := by
  unfold k
  have hb : (b:ℝ) + 2 ≠ 0 := by positivity
  field_simp

theorem sum_cos_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x+y < π) :
    0 < cos x + cos y := by
  have h := cos_lt_cos_of_nonneg_of_le_pi hx (by linarith : π-y ≤ π) (by linarith : x < π-y)
  rw [cos_pi_sub] at h
  linarith

theorem waveA_pos (b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ b) :
    0 < waveA b x y := by
  have hu := u_pos b
  have ht : u b * (x+1) + u b * (y+1) < π := by
    rw [← mul_add, ← level_u b]
    exact mul_lt_mul_of_pos_left (by linarith) hu
  have ax : 0 < u b * (x+1) := by positivity
  have ay : 0 < u b * (y+1) := by positivity
  exact mul_pos (mul_pos (sin_pos_of_pos_of_lt_pi ax (by linarith))
    (sin_pos_of_pos_of_lt_pi ay (by linarith))) (sum_cos_pos ax.le ay.le ht)

theorem waveB_pos (b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ b) :
    0 < waveB b x y := by
  have hk := k_pos b
  have ht : k b * (x+y+1) < π/2 := by
    rw [← level_k b]
    exact mul_lt_mul_of_pos_left (by linarith) hk
  have h₁ := mul_lt_mul_of_pos_left (by linarith : x-y < x+y+1) hk
  have h₂ := mul_lt_mul_of_pos_left (by linarith : -(x+y+1) < x-y) hk
  rw [mul_neg] at h₂
  apply mul_pos <;> apply cos_pos_of_mem_Ioo <;> constructor <;> linarith

theorem factorA_pos {b : ℕ} (h : 0 < b) : 0 < factorA b := by
  have hu := u_pos b
  have hb : 0 < (b:ℝ) := by exact_mod_cast h
  have ht : u b + 2*u b < π := by nlinarith [level_u b]
  exact div_pos (sum_cos_pos hu.le (by positivity) ht) (by norm_num)

theorem factorB_pos (b : ℕ) : 0 < factorB b := by
  have hk := k_pos b
  have hb : 0 ≤ (b:ℝ) := by positivity
  have ht : 0 + 2*k b < π := by nlinarith [level_k b,pi_pos]
  simpa [factorB] using (div_pos (sum_cos_pos (le_refl 0) (by positivity) ht)
    (by norm_num : (0:ℝ)<2))

theorem factorB_cos (b : ℕ) : factorB b = cos (k b)^2 := by
  rw [factorB, cos_two_mul]
  ring

end RenewableSelfRevision.Triangle
