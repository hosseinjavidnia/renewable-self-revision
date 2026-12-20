import RenewableSelfRevision.Sparse.Continuum

/-! Test the finite convex functions at weights parameterized by
an interior continuum wave number. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Residual
open Finset Matrix Relation Filter Real Set
open scoped Classical Topology

def angle (t : ℝ) (B : ℕ) := t/((B:ℝ)+1)
def trial (t : ℝ) (B : ℕ) := weight B (angle t B)
def kernelPart (B : ℕ) (k : ℝ) := (B:ℝ)^2 * (2*log (cos k))

variable {t : ℝ}

theorem size_top : Tendsto (fun B : ℕ => (B:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem angle_zero (t : ℝ) : Tendsto (angle t) atTop (𝓝 0) := size_top.const_div_atTop _

theorem angle_mem (ht : t ∈ Ioo 0 π) : ∀ᶠ B in atTop, angle t B ∈ domain B := by
  filter_upwards [(angle_zero t).eventually (gt_mem_nhds (sub_pos.mpr ht.2))] with B hB
  have hp := ht.1
  refine ⟨by unfold angle; positivity,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  have hh : angle t B * ((B:ℝ)+2) = t + angle t B := by unfold angle; field_simp; ring
  rw [hh]
  linarith

theorem ratio_angle (t : ℝ) (B : ℕ) :
    ratio B (angle t B) = sin (t + angle t B) / sin t := by
  have hh : ((B:ℝ)+2) * angle t B = t + angle t B := by unfold angle; field_simp; ring
  rw [ratio,hh,show ((B:ℝ)+1)*angle t B = t by unfold angle; field_simp]

theorem trial_limit (ht : t ∈ Ioo 0 π) : Tendsto (trial t) atTop (𝓝 (Robin.beta t)) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have ha : Tendsto (angle t) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨angle_zero t,Eventually.of_forall fun B =>
      (div_pos ht.1 (show (0:ℝ) < B+1 by positivity)).ne'⟩
  have hh : Tendsto (fun B => B * angle t B) atTop (𝓝 t) := by
    have hu := (tendsto_const_nhds (x:=t)).sub (angle_zero t)
    rw [sub_zero] at hu
    exact hu.congr fun B => by unfold angle; field_simp; ring
  have hd := ((hasDerivAt_sin t).log hs.ne').tendsto_slope_zero.comp ha
  have hu := hh.neg.mul hd
  rw [show -t*(cos t / sin t) = Robin.beta t by rw [Robin.beta,mul_div_assoc]] at hu
  refine hu.congr' ?_
  filter_upwards [angle_mem ht] with B hB
  have hh' := sin_pos_of_pos_of_lt_pi (lengths hB).2.1.1 (lengths hB).2.1.2
  rw [show ((B:ℝ)+2)*angle t B = t + angle t B by unfold angle; field_simp; ring] at hh'
  simp only [trial,weight,ratio_angle,log_div hh'.ne' hs.ne',Function.comp_apply,smul_eq_mul]
  have hp : 0 < angle t B := hB.1
  field_simp

theorem kernel_limit (ht : t ∈ Ioo 0 π) :
    Tendsto (fun B => kernelPart B (angle t B)) atTop (𝓝 (-(t^2))) := by
  have hh : Tendsto (fun B : ℕ => (B:ℝ)/(B+1)) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x:=(1:ℝ))).sub (angle_zero 1)
    rw [sub_zero] at hu
    exact hu.congr fun B => by unfold angle; field_simp; ring
  have h := ((hh.pow 2).mul ((Robin.sin_rate ht.1).comp size_top)).const_mul 2
  rw [show 2*((1:ℝ)^2*(-(t^2)/2)) = -(t^2) by ring] at h
  exact h.congr fun B => by simp only [kernelPart,angle,Function.comp_apply]; field_simp

theorem noise_limit {z : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun B : ℕ => (B:ℝ)^2*log (cosh (z B/B))) atTop (𝓝 (a^2/2)) := by
  have hn : Tendsto (fun B : ℕ => (B:ℝ) / z B) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact Tendsto.atTop_mul_pos (inv_pos.mpr ha) tendsto_natCast_atTop_atTop (hz.inv₀ ha.ne')
  have h := (hz.pow 2).mul ((Robin.hyperbolic_rate (show (0:ℝ) < 1 from one_pos)).comp hn)
  rw [show a^2*((1:ℝ)^2/2) = a^2/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [hz.eventually (lt_mem_nhds ha)] with B hp
  simp only [Function.comp_apply,one_div,inv_div]
  field_simp

theorem trial_cost (ht : t ∈ Ioo (π/2) π) :
    Tendsto (fun B => objective B (trial t B)) atTop (𝓝 (curve t)) := by
  have h := (kernel_limit (inside ht)).add (noise_limit (param_pos ht) (trial_limit (inside ht)))
  refine h.congr' ?_
  filter_upwards [angle_mem (inside ht),eventually_gt_atTop 0] with B hb hB
  rw [objective,mul_add,trial,rho_eq hB hb]
  rfl

end RenewableSelfRevision.Sparse.Residual
