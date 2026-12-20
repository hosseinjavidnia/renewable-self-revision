import RenewableSelfRevision.Recovery.Evidence
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Gauge
variable {h x d : ℝ}

def f : Plant → Bool → ℝ → ℝ
  | .catalyst,b,t => race (4+sign b*(1+t))
  | .exchange,b,t => routing (sign b*(1+t))

theorem local_rate (i : Plant) (b : Bool) :
    f i b 0 ∈ Ioo (0:ℝ) 1 ∧ 0.027 < sign b * deriv (f i b) 0 ∧
    HasDerivAt (f i b) (deriv (f i b) 0) 0 := by
  have he : |sign b| = 1 := by cases b <;>norm_num [sign]
  have hs := abs_le.mp he.le
  have ha := ((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul (sign b)
  rw [mul_one] at ha
  have hw : sign b^2 = 1 := by rw [←sq_abs,he,one_pow]
  cases i with
  | catalyst =>
    let x := 4+sign b*(1+0)
    have hx : x ∈ Icc (3:ℝ) 5 := by
      unfold x;simp;constructor <;>linarith [hs.1,hs.2]
    obtain ⟨v,hv,hv'⟩ := Leaf.sensitivity hx
    have H : HasDerivAt (f .catalyst b) (v*sign b) 0 := by have hg := hv'.comp 0 (ha.const_add 4); exact hg
    rw [H.deriv]
    obtain ⟨hl,hu⟩ := race_bounds hx.1
    have hh : 0 < x := by linarith [hx.1]
    refine ⟨⟨lt_trans (by positivity) hl,hu.trans ((div_lt_one (by positivity)).mpr
      (by linarith))⟩,?_,H⟩
    rw [show sign b*(v*sign b) = v by linear_combination v*hw]; exact hv.1
  | exchange =>
    let x := sign b*(1+0)
    let v := routing x * (1-routing x)*log 19
    have H : HasDerivAt (f .exchange b) (v*sign b) 0 :=
      by have hg := (Hardware.Threat.logistic x).comp 0 ha;exact hg
    rw [H.deriv]
    have hh : 0.139 < v := Leaf.lottery_slope (by simpa [abs_le,x] using he.le)
    refine ⟨⟨by unfold f routing;positivity,?_⟩,?_,H⟩
    · unfold f routing
      rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_right _ (exp_pos _)
    rw [show sign b*(v*sign b) = v by linear_combination v*hw]
    linarith

def central (g : ℝ → ℝ) (h : ℝ) := (g h-g (-h))/(2*h)

theorem converge {g : ℝ → ℝ} (hd : HasDerivAt g d 0) :
    Tendsto (central g) (𝓝[>] 0) (𝓝 d) := by
  have ha := hd.tendsto_slope_zero_right
  have hb := (hd.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)).tendsto_slope_zero_right
  have hh := (ha.sub hb).div_const 2
  rw [show (d-d*(-1))/2=d by ring] at hh
  refine hh.congr' ?_
  filter_upwards with y
  change (y⁻¹ • (g (0+y)-g 0) - y⁻¹ • (g (-(0+y))-g (-0)))/2 = central g y
  simp [central,smul_eq_mul];ring

def Good (h : ℝ) := 0 < h ∧ h < 1/2 ∧
  ∀ i b, f i b h ∈ Ioo (0:ℝ) 1 ∧ f i b (-h) ∈ Ioo (0:ℝ) 1 ∧
      |central (f i b) h-deriv (f i b) 0| < 0.001

theorem standard : ∃ t : ℚ, Good t := by
  have ht (i : Plant) (b : Bool) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, f i b h ∈ Ioo (0:ℝ) 1 ∧ f i b (-h) ∈ Ioo (0:ℝ) 1 ∧
      |central (f i b) h-deriv (f i b) 0| < 0.001 := by
    obtain ⟨hm,_,hd⟩ := local_rate i b
    have hh := hd.continuousAt.eventually (isOpen_Ioo.mem_nhds hm)
    have hv : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).neg
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hv.eventually hh,
      (converge hd).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 0.001))]
      with y h h' hg
    exact ⟨h,h',by simpa [Metric.mem_ball,Real.dist_eq] using hg⟩
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, Good h := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2) : ∀ᶠ x in 𝓝 (0:ℝ), x < 1/2).filter_mono
        nhdsWithin_le_nhds,eventually_all.mpr (ht .catalyst),eventually_all.mpr (ht .exchange)]
      with h hh hl h₁ h₂
    exact ⟨hh,hl,fun i => by cases i;exact h₁;exact h₂⟩
  obtain ⟨u,hu,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn hu
  exact ⟨q,hh (by rw [Real.dist_eq,sub_zero,abs_of_pos h₀];exact h₁) h₀⟩

end Gauge
end Tape
end RenewableSelfRevision.Recovery
