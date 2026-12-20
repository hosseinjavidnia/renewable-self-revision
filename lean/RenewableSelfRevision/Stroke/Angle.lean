import RenewableSelfRevision.Stroke.Price

/-! Locating the positive sine mode without asymptotics. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {k : ℝ}

def low (B : ℕ) := π/(2*(B:ℝ)+3)
def high (B : ℕ) := π/((B:ℝ)+2)

theorem low_pos (B : ℕ) : 0 < low B := by unfold low; positivity
theorem endpoints (B : ℕ) : low B ≤ high B :=
  div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) B)])

theorem high_third (hB : 0 < B) : high B ≤ π/3 :=
  div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    (by linarith [show (1:ℝ) ≤ B by exact_mod_cast hB])

theorem level (B : ℕ) : ((B:ℝ)+2)*high B = π := mul_div_cancel₀ _ (by positivity)

theorem level_low (B : ℕ) :
    ((B:ℝ)+2)*low B = π-((B:ℝ)+1)*low B := by
  have he : (2*(B:ℝ)+3)*low B = π := mul_div_cancel₀ _ (by positivity)
  linarith

theorem interior (hk : k ∈ Set.Icc (low B) (high B)) :
    0 < k ∧ ((B:ℝ)+1)*k < π := by
  have hp := (low_pos B).trans_le hk.1
  refine ⟨hp,?_⟩
  have h := mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ (B:ℝ)+2 by positivity)
  rw [level] at h
  linarith

theorem angle_ex (B : ℕ) (hs : 0 ≤ s) :
    ∃ k ∈ Set.Icc (low B) (high B),
      sin (((B:ℝ)+2)*k) = ratio ρ s*sin (((B:ℝ)+1)*k) := by
  let f := fun t => sin (((B:ℝ)+2)*t) - ratio ρ s*sin (((B:ℝ)+1)*t)
  have hlo : 0 ≤ f (low B) := by
    unfold f
    rw [level_low,sin_pi_sub]
    have ht := interior (k:=low B) ⟨le_rfl,endpoints B⟩
    have hu := sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) ht.2
    exact sub_nonneg.mpr (mul_le_of_le_one_left hu.le (ratio_le ρ s hs))
  have hhi : f (high B) ≤ 0 := by
    unfold f
    rw [level,sin_pi]
    have ht := interior (k:=high B) ⟨endpoints B,le_rfl⟩
    have hu := sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) ht.2
    linarith [mul_pos (ratio_pos ρ s) hu]
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc' (endpoints B)
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ _ from ⟨hhi,hlo⟩)
  exact ⟨k,hk,sub_eq_zero.mp he⟩

def angle (ρ : Coupling) (B : ℕ) (s : ℝ) :=
  (angle_ex ρ |s| B (abs_nonneg s)).choose

theorem angle_mem (B : ℕ) : angle ρ B s ∈ Set.Icc (low B) (high B) :=
  (angle_ex ρ |s| B (abs_nonneg s)).choose_spec.1

theorem boundary (B : ℕ) (hs : 0 ≤ s) :
    sin (((B:ℝ)+2)*angle ρ B s) = ratio ρ s*sin (((B:ℝ)+1)*angle ρ B s) := by
  have h := (angle_ex ρ |s| B (abs_nonneg s)).choose_spec.2
  change sin (_ * angle ρ B s) = ratio ρ |s| * sin (_ * angle ρ B s) at h
  rw [abs_of_nonneg hs] at h
  exact h

theorem cos_high (hB : 0 < B) : 1/2 ≤ cos (high B) := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi ((low_pos B).le.trans (endpoints B))
    (by linarith [pi_pos]) (high_third hB)

end RenewableSelfRevision.Stroke
