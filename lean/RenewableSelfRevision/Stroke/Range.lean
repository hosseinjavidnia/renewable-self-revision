import RenewableSelfRevision.Stroke.Root

/-! A uniform compact interval for the capacity times the minimising price. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)

theorem scale_zero : 2*scale ρ 0 = 1 := by
  have hh := product ρ 0
  rw [sinh_zero] at hh
  nlinarith [scale_pos ρ 0]

theorem root_zero (B : ℕ) : root ρ B 0 = cos (low B) := by
  have h := root_bounds ρ 0 (q:=1) (k:=low B) ⟨le_rfl,endpoints B⟩
    (by rw [level_low,sin_pi_sub,one_mul])
  have he : left ρ 0 = scale ρ 0 := by
    simp only [left,sinh_zero,cosh_zero]
    linarith [scale_zero ρ]
  rw [scale_zero,one_mul,he,mul_one,sub_self,min_self,max_self,add_zero] at h
  exact le_antisymm h.2 h.1

theorem cos_high_pos (hB : 0 < B) : 0 < cos (high B) := by linarith [cos_high hB]

theorem tight_range (hB : 0 < B) (hs : 0 ≤ s) (h : root ρ B s ≤ 1) :
    √(1-ρ.val^2) * s * cos (high B) ≤ sin (high B) := by
  have hl := (high_bounds ρ s B).1.trans h
  have hc := cos_high_pos hB
  have hp := mul_pos (mul_pos two_pos (scale_pos ρ s)) hc
  have hi := pow_le_pow_left₀ hp.le hl 2
  rw [mul_pow,product] at hi
  have hs' := self_le_sinh_iff.mpr hs
  have hn := sin_nonneg_of_nonneg_of_le_pi ((low_pos B).le.trans (endpoints B))
    (by linarith [high_third hB,pi_pos])
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs' (sqrt_nonneg (1-ρ.val^2))) hc.le)
  apply le_of_sq_le_sq _ hn
  rw [mul_pow,mul_pow,sq_sqrt (parity ρ)]
  nlinarith only [hi,sin_sq_add_cos_sq (high B)]

def bound := 2*π/√(1-ρ.val^2)

theorem bound_nn : 0 ≤ bound ρ := by unfold bound; positivity

theorem scaled_bound (hB : 0 < B) (hs : 0 ≤ s) (h : root ρ B s ≤ 1) (hr : ρ.val < 1) :
    B*s ≤ bound ρ := by
  have hl := (tight_range ρ s hB hs h).trans (sin_le ((low_pos B).le.trans (endpoints B)))
  have hp : 0 < 1-ρ.val^2 := by nlinarith [ρ.property.1]
  have hw : √(1-ρ.val^2)*s * (1/2) ≤ high B :=
    le_trans (mul_le_mul_of_nonneg_left (cos_high hB) (by positivity)) hl
  have hu := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) B)
  have he := level B
  rw [bound,le_div_iff₀ (sqrt_pos.mpr hp)]
  linarith [(low_pos B).trans_le (endpoints B)]

theorem continuous_root (B : ℕ) : Continuous (root ρ B) := by
  convert ((device ρ B).pressure_continuous mark).rexp using 1
  funext t
  exact (exp_log (root_pos ρ t B)).symm

theorem minimum_ex (hB : 0 < B) (hr : ρ.val < 1) :
    ∃ t, 0 ≤ t ∧ B*t ≤ bound ρ ∧ ∀ u, root ρ B t ≤ root ρ B u := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 (bound ρ / B) := ⟨le_rfl,div_nonneg (bound_nn ρ) (by positivity)⟩
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,h0⟩ (continuous_root ρ B).continuousOn
  have ht0 : root ρ B t ≤ root ρ B 0 := hmin h0
  have he := ht0.trans ((root_zero ρ B).le.trans (cos_le_one _))
  refine ⟨t,ht.1,scaled_bound ρ t hB ht.1 he hr,fun u => le_trans ?_ (root_abs ρ u B)⟩
  rcases le_total (root ρ B |u|) 1 with h|h
  · have hb := scaled_bound ρ |u| hB (abs_nonneg u) h hr
    rw [mul_comm] at hb
    exact hmin (show |u| ∈ Set.Icc 0 (bound ρ / B) from
      ⟨abs_nonneg u,(le_div_iff₀ (by positivity : 0 < (B:ℝ))).mpr hb⟩)
  · exact he.trans h

end RenewableSelfRevision.Stroke
