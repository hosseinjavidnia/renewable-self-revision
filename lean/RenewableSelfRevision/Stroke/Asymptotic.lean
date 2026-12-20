import RenewableSelfRevision.Stroke.AngleLimit

/-! Second-order discrete rate for every convergent scaled price. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {p : ℕ → ℕ} {u k : ℕ → ℝ} {l K : ℝ}

theorem square_log {x : ℕ → ℝ} (hx : Tendsto (fun n => (x n)^2) atTop (𝓝 1))
    (ha : Tendsto (fun n => (p n:ℝ)^2 * ((x n)^2-1)) atTop (𝓝 l)) :
    Tendsto (fun n => (p n:ℝ)^2 * log (x n)) atTop (𝓝 (l/2)) := by
  have hd := hasDerivAt_log one_ne_zero
  have hh := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hx
  rw [dslope_same,hd.deriv,inv_one] at hh
  have h := (ha.mul hh).div_const 2
  rw [mul_one] at h
  refine h.congr fun n => ?_
  have he := sub_smul_dslope log 1 (x n^2)
  rw [smul_eq_mul,log_one,sub_zero,log_pow,Nat.cast_ofNat] at he
  simp only [Function.comp_apply,mul_assoc,he]
  ring

theorem cosine_log (hp : Tendsto p atTop atTop) (hk : scaled p k K) :
    Tendsto (fun n => (p n:ℝ)^2 * log (cos (k n))) atTop (𝓝 (-(K^2)/2)) := by
  refine square_log ?_ ?_
  · simpa only [Function.comp_apply,cos_zero,one_pow] using
      (((continuous_cos.tendsto 0).comp (shrink hp hk)).pow 2)
  · have hh := scaled_sin hp hk
    unfold scaled at hh
    refine (hh.pow 2).neg.congr fun n => ?_
    dsimp
    linear_combination -(p n:ℝ)^2 * sin_sq_add_cos_sq (k n)

theorem scale_log (hp : Tendsto p atTop atTop) (hu : scaled p u l) :
    Tendsto (fun n => (p n:ℝ)^2 * log (2*scale ρ (u n))) atTop (𝓝 ((1-ρ.val^2)*l^2/2)) := by
  refine square_log ?_ ?_
  · simp only [product]
    have hh := (((continuous_sinh.tendsto 0).comp (shrink hp hu)).pow 2).const_mul (1-ρ.val^2)
    simpa only [Function.comp_apply,sinh_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,add_zero]
      using hh.const_add 1
  · have hh := scaled_sinh hp hu
    unfold scaled at hh
    refine ((hh.pow 2).const_mul (1-ρ.val^2)).congr fun n => ?_
    dsimp
    rw [product]
    ring

def curve (l : ℝ) := Robin.eigen (ρ.val*l) - (1-ρ.val^2)*l^2

theorem limit_trial (hp : Tendsto p atTop atTop) (hu : scaled p u l)
    (hs : ∀ᶠ n in atTop, 0 ≤ u n) :
    Tendsto (fun n => (p n:ℝ)^2 * log (root ρ (p n) (u n))) atTop (𝓝 (-(curve ρ l)/2)) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨K,_,w,hw,ht⟩ := isCompact_Icc.tendsto_subseq
    (fun n => angle_box ρ (u (v n)) (p (v n)))
  let z := v ∘ w
  have hz : Tendsto z atTop atTop := hv.comp hw.tendsto_atTop
  have hp' := hp.comp hz
  have hu' : scaled (p ∘ z) (u ∘ z) l := Tendsto.comp hu hz
  have hk : scaled (p ∘ z) (fun n => angle ρ (p (z n)) (u (z n))) K := ht
  have he := (angle_result ρ hp' hu' (hz.eventually hs) hk).2.2
  have hh := (scale_log ρ hp' hu').add (cosine_log hp' hk)
  rw [he,show (1-ρ.val^2)*l^2/2 + -(Robin.eigen (ρ.val*l))/2 = -(curve ρ l)/2 by unfold curve; ring] at hh
  refine ⟨w,hh.congr' ?_⟩
  filter_upwards [hz.eventually hs] with n hn
  change _ + _ = (p (z n):ℝ)^2 * log (root ρ (p (z n)) (u (z n)))
  have hh' := root_pos ρ (u (z n)) (p (z n))
  rw [at_angle _ _ _ hn] at hh' ⊢
  rw [log_mul (mul_pos two_pos (scale_pos ρ _)).ne' (right_ne_zero_of_mul hh'.ne'),mul_add]
  rfl

end RenewableSelfRevision.Stroke
