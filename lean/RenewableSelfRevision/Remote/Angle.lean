import RenewableSelfRevision.Remote.Factor

/-! A positive mode for all sufficiently large integral capacities. -/
noncomputable section
namespace RenewableSelfRevision.Remote
open Filter Real
open scoped Classical Topology

variable {B : ℕ} {p k : ℝ}

def Large (B : ℕ) (p k : ℝ) := Mode B p k ∧ π/2 ≤ ((B:ℝ)+1)*k
def angle (p : ℝ) (B : ℕ) :=
  if h : ∃ k, Large B p k then h.choose else 0

theorem offset_top (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)+c) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem large_exists (hp : 0 < p) (hp' : p < 1) :
    ∀ᶠ B in atTop, Large B p (angle p B) := by
  have ht := ((continuous_sin.tendsto 0).comp ((offset_top 1).const_div_atTop (π/2))).const_mul
    (1-p)
  rw [sin_zero,mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hp,eventually_gt_atTop 1] with B hB hB'
  have hb : (1:ℝ) < B := by exact_mod_cast hB'
  let a := (B:ℝ)+1
  have ha : 0 < a := by unfold a; linarith
  let f := fun t => p*sin t - (1-p)*sin (t/a)
  have hc : Continuous f := by unfold f; fun_prop
  have hl : 0 ≤ f (π/2) := by
    unfold f
    rw [sin_pi_div_two,mul_one]
    exact sub_nonneg.mpr hB.le
  have hh : f π < 0 := by
    unfold f
    rw [sin_pi,mul_zero]
    apply sub_neg.mpr
    exact mul_pos (sub_pos.mpr hp') (sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self pi_pos (show 1 < a by unfold a; linarith)))
  obtain ⟨t,⟨ht1,ht2⟩,he⟩ := intermediate_value_Icc' (show π/2 ≤ π by linarith [pi_pos])
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f π) (f (π/2)) from ⟨hh.le,hl⟩)
  have hu : t < π := ht2.lt_of_ne (by rintro rfl; exact hh.ne he)
  have hd : 0 < t / a := div_pos (by linarith [pi_pos]) ha
  have hd' : t/a < π/2 := lt_trans (div_lt_div_of_pos_right hu ha)
    (div_lt_div_of_pos_left pi_pos (by norm_num) (by unfold a; linarith))
  have hk : ∃ k, Large B p k := by
    refine ⟨t/a,?_⟩
    have hs : ((B:ℝ)+1) * (t/a) = t := mul_div_cancel₀ _ ha.ne'
    refine ⟨⟨by omega,hp.le,hp'.le,hd,by rwa [hs],?_,?_⟩,by rwa [hs]⟩
    · rw [hs]
      exact sub_eq_zero.mp he
    rw [root,hs]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hp.le
      (cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith [pi_pos]))).trans_lt
      (mul_pos (sub_pos.mpr hp') (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hd'⟩)))
  rw [angle,dif_pos hk]
  exact hk.choose_spec

theorem angle_zero (hp : 0 < p) (hp' : p < 1) : Tendsto (angle p) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((offset_top 1).const_div_atTop π) ?_ ?_
  · filter_upwards [large_exists hp hp'] with B hB using hB.1.left.le
  filter_upwards [large_exists hp hp'] with B hB
  exact (le_div_iff₀ (by positivity : 0 < (B:ℝ)+1)).mpr (by rw [mul_comm]; exact hB.1.right.le)

theorem angle_pi (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun B : ℕ => ((B:ℝ)+1)*angle p B) atTop (𝓝 π) := by
  have ht := ((continuous_sin.tendsto 0).comp (angle_zero hp hp')).const_mul ((1-p)/p)
  rw [sin_zero,mul_zero] at ht
  have hu := ((continuous_arcsin.tendsto 0).comp ht).const_sub π
  rw [arcsin_zero,sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [large_exists hp hp'] with B hB
  simp only [Function.comp_apply,div_mul_eq_mul_div,←hB.1.match_sine,
    mul_div_cancel_left₀ _ hp.ne']
  have hm := hB.1.right
  have hl := hB.2
  rw [←sin_pi_sub (((B:ℝ)+1)*angle p B),arcsin_sin (by linarith [pi_pos]) (by linarith)]
  ring

theorem angle_scale (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun B : ℕ => (B:ℝ)*angle p B) atTop (𝓝 π) := by
  have hh := (angle_pi hp hp').sub (angle_zero hp hp')
  rw [sub_zero] at hh
  exact hh.congr (by intro n; ring)

theorem root_one (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun B : ℕ => root B p (angle p B)) atTop (𝓝 1) := by
  have hh := (((continuous_cos.tendsto 0).comp (angle_zero hp hp')).const_mul (1-p)).sub
    (((continuous_cos.tendsto π).comp (angle_pi hp hp')).const_mul p)
  rw [cos_zero,cos_pi,show (1-p)*1 - p*(-1) = 1 by ring] at hh
  exact hh

theorem Mode.polynomial (h : Mode B p k) :
    (1 - root B p k) * (root B p k - (1-2*p)) =
      2*(1-p)*root B p k*(1-cos k) := by
  unfold root
  linear_combination (1-p)^2 * sin_sq_add_cos_sq k -
    p^2 * sin_sq_add_cos_sq (((B:ℝ)+1)*k) + congrArg (fun x : ℝ => x^2) h.match_sine

end RenewableSelfRevision.Remote
