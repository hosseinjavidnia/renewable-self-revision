import RenewableSelfRevision.Nonlinear.Splice

/-! A strictly positive exponential lower bound on survival. Compactness
controls the drift only on the allowed set. A Gaussian comparison with
the drift-free process then suffices for arbitrary finite horizons. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T γ : ℝ}

structure Domain (G : Set (κ → ℝ)) : Prop where
  compact : IsCompact G
  down : Coefficient.Downward G
  inside : ∃ γ : ℝ, 0 < γ ∧ (fun _ => γ) ∈ G

theorem zero_lip : LipschitzWith 0 (0 : (κ → ℝ) → (κ → ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y => by simp

theorem zero_flow (w : Path κ T) :
    flow 0 0 w = reflect 0 (center w) := by
  have he (v : Path κ T) : integ 0 v = 0 := by
    apply ContinuousMap.ext
    intro t
    rw [integ_apply _ _ zero_lip.continuous]
    simp
  rw [flow_eq 0 w zero_lip,he,add_zero]

theorem zero_exp (hg : Domain G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → exp (-A*(T+1)) ≤ prob D 0 G T := by
  obtain ⟨γ,hγ,hi⟩ := hg.inside
  obtain ⟨A,hA,hp⟩ := Coefficient.wiener_small_ball D (half_pos hγ)
  refine ⟨A,hA,fun T ht => (hp T ht).trans ?_⟩
  rw [prob_event D zero_lip hg.compact.isClosed]
  refine measureReal_mono ?_
  intro w hw t
  have hh (s : Time T) (j : κ) : |center (restrictPath T w) s j| ≤ γ/2 := by
    rw [window_diff,← Real.norm_eq_abs]
    exact (norm_le_pi_norm ..).trans (hw _ s.property)
  rw [zero_flow]
  apply hg.down _ hi _ (reflect_nonneg 0 _ t)
  intro j
  rw [reflect_le]
  change (0:ℝ) + _ ≤ _ ∧ _
  refine ⟨by linarith [(abs_le.mp (hh t j)).2],?_⟩
  intro s _
  linarith [(abs_le.mp (hh t j)).2,(abs_le.mp (hh s j)).1]

variable [DecidableEq ι]

theorem bounded_change (hs : Function.Surjective D) (hb : Continuous b) (hg : Domain G) :
    ∃ A : ℝ, 0 ≤ A ∧ Change D 0 b G A := by
  obtain ⟨C,hC,h⟩ := change_bound hs
  obtain ⟨M,hM⟩ := hg.compact.bddAbove_image hb.norm.continuousOn
  refine ⟨C*M^2,by positivity,h _ _ _ _ fun x hx => ?_⟩
  rw [Pi.zero_apply,dist_zero_left]
  exact hM ⟨x,hx,rfl⟩

theorem prob_exp (hs : Function.Surjective D) (hb : LipschitzWith K b) (hg : Domain G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → exp (-A*(T+1)) ≤ prob D b G T := by
  obtain ⟨A,hA,ha⟩ := bounded_change D hs hb.continuous hg
  obtain ⟨R,hR,hr⟩ := zero_exp D hg
  have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  refine ⟨2*R+A,by positivity,?_⟩
  intro T ht
  have he := (hr T ht).trans (compare_prob D hs hpq zero_lip hb hg.compact ha ht)
  have hf := (div_le_iff₀ (exp_pos (((2:ℝ)-1)*T*A/2))).mpr
    (he.trans_eq (mul_comm ..))
  rw [← Real.exp_sub] at hf
  have hh := pow_le_pow_left₀ (exp_pos _).le hf 2
  rw [← Real.exp_nat_mul,← Real.sqrt_eq_rpow,sq_sqrt (show 0 ≤ prob D b G T from measureReal_nonneg)] at hh
  refine le_trans (exp_le_exp.mpr ?_) hh
  push_cast
  linarith

theorem prob_pos (hs : Function.Surjective D) (hb : LipschitzWith K b) (hg : Domain G)
    (ht : 0 ≤ T) : 0 < prob D b G T := by
  obtain ⟨_,_,h⟩ := prob_exp D hs hb hg
  exact (exp_pos _).trans_le (h T ht)

end RenewableSelfRevision.Nonlinear
