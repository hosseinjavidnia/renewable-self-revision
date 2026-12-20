import RenewableSelfRevision.Recovery.Exchange
import RenewableSelfRevision.JointLearning.Accepted
import RenewableSelfRevision.JointLearning.Projection
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Commit RenewableSelfRevision.JointLearning

theorem scale {x y s : ℝ} (hs : |s|=1) (hy : 0 < s*y)
    (hx : |x/y| ∈ Ioo (0:ℝ) (1/10)) :
    let α := 2/max |x| |y|
    let d := (-α) • pair x y
    α = 2/|y| ∧ 0 < α ∧ d true = -2*s ∧ 0 < |d false| ∧ |d false| < 0.2 ∧
    ‖d‖ < 2.011 ∧ ‖d‖ < 9/4 ∧ ‖P d‖ = 2 ∧
    α*y^2 = 2*|y| ∧ α*y^2 ≥ ‖P d‖ * ‖P (pair x y)‖ / 2 ∧
    y^2/(x^2+y^2) = 1/(1+(x/y)^2) ∧ y^2/(x^2+y^2) ∈ Ioo (0.99:ℝ) 1 := by
  intro α d
  have he : |y| = s*y := by simpa [abs_mul,hs] using abs_of_pos hy
  have hn : 0 < |y| := he.symm ▸ hy
  have hh := hx.2
  rw [abs_div,div_lt_iff₀ hn] at hh
  have ht : α = 2/|y| := by unfold α;rw [max_eq_right (by linarith : |x| ≤ |y|)]
  have hp : 0 < α := by rw [ht]; positivity
  obtain ⟨_,h₁,h₂⟩ := detent hs hy zero_lt_one
  rw [mul_one,mul_one] at h₁
  rw [mul_one] at h₂
  have hb : d true = -2*s := by
    change -α*y = _
    rw [ht];linarith
  have ha : |d false| = 2*|x/y| := by
    change |(-α)*x| = _
    rw [abs_mul,abs_neg,abs_of_pos hp,ht,abs_div];ring
  have h₃ : |d false| < 0.2 := by linarith [hx.2]
  have h₄ : (d false)^2 < 0.2^2 := by
    rw [←sq_abs];gcongr
  have h₅ : (d true)^2 = 4 := by rw [hb,mul_pow,←sq_abs s,hs];norm_num
  have h₆ : ‖d‖ < 2.011 := by nlinarith [energy d]
  have h₇ : ‖P d‖ = 2 := by
    have hu := energy (P d)
    rw [left,right,h₅] at hu
    nlinarith [norm_nonneg (P d)]
  have h₈ : ‖P (pair x y)‖ = |y| := by
    have hu := energy (P (pair x y))
    rw [left,right,second,←sq_abs y] at hu
    nlinarith [norm_nonneg (P (pair x y)),abs_nonneg y]
  have h₉ : y^2/(x^2+y^2) = 1/(1+(x/y)^2) := by
    have hne := abs_pos.mp hn
    have hz : 0 < x^2+y^2 := by positivity
    field_simp
    ring
  refine ⟨ht,hp,hb,by linarith [hx.1],h₃,h₆,by linarith,h₇,by rwa [ht],
    by rw [h₇,h₈,ht];linarith,h₉,?_⟩
  rw [h₉,←sq_abs]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith [hx.1,hx.2]),
    (div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_pos hx.1])⟩


theorem switch (w b j k : Four) (x u : V) {s : ℝ} (hs : |s|=1)
    (hx : x true = s) (hu : u false = 0) (hd : |(x+u) true| ≤ 1)
    (hk : 0 < s * gradient w k) (hj : |gradient w j / gradient w k| ∈ Ioo (0:ℝ) (1/10))
    (p c a : ℝ) (hp : 4 < dist p c) (ha : 4 < dist a p) (hb : 4 < dist a c) :
    let g := rateRow w j k
    let α := 2/max |g false| |g true|
    let d₀ := (-α) • g
    let d := P d₀
    let F := loss w b j k x 0
    let T := Learning.residual (node p) (node c) (u-d) (d₀-d)
    let T' := Learning.residual (node p) (node c) (u-d) (0:V)
    (x+d) true = -s ∧ (x+d) false = x false ∧
    ‖d₀‖ < 2.011 ∧ ‖d‖ = 2 ∧
    F x - F (x+d₀) = α*‖g‖^2 ∧ 0 < α*‖g‖^2 ∧
    F x - F (x+d) = 2*|g true| ∧
    (F x - F (x+d))/(F x - F (x+d₀)) = fraction A P g ∧
    fraction A P g ∈ Ioo 0.99 1 ∧
    x+d+T c = x+d₀ ∧ x+d+T p = x+u ∧ x+d+T a = x+d ∧
    x+d+T' p = x+u ∧ (∀ z, 1 ≤ dist z p → 1 ≤ dist z c → T' z = 0) ∧
    (∀ i, |(u-d) i| ≤ 2 ∧ |(d₀-d) i| < 0.2) ∧
    (∀ r ∈ Icc (0:ℝ) 1, |(x+r • d₀) true| ≤ 1 ∧ |(x+r • d) true| ≤ 1) ∧
    (∀ D h t (r : ℝ), behaviour D h t (x+r • d) = behaviour D h t x) := by
  intro g α d₀ d F T T'
  obtain ⟨_,hα,hy,_,hta,hb',_,hpd,hh,_,_,hf⟩ := scale hs hk hj
  change d₀ true = -2*s at hy
  have hy' : d true = -2*s := hy
  have hl : d false = 0 := left _
  have hx' : (x+d) true = -s := by rw [PiLp.add_apply,hx,hy'];ring
  have hn : g true ≠ 0 := by
    change gradient w k ≠ 0;intro e;rw [e,mul_zero] at hk;exact lt_irrefl _ hk
  have hh' (z : V) : F x - F (x+z) = -⟪g,z⟫ := (neg_sub _ _).symm.trans
    (congrArg Neg.neg (difference w b j k x 0 x z))
  have hg : F x - F (x+d₀) = α*‖g‖^2 := by
    rw [hh',energy];simp [euclid,d₀];ring
  have hv : F x - F (x+d) = α*(g true)^2 := by
    rw [hh'];simp [euclid,d,d₀];ring
  have hr : 0 < α*‖g‖^2 := by
    rw [energy]
    change 0 < α at hα
    positivity
  obtain ⟨hc,he,hf',_,ho,hi⟩ := endpoints p c a hp ha hb x u 0 d₀ d hu hl
  rw [zero_add] at hc he hf' hi
  have hc' : Learning.residual (node p) (node c) u 0 c = 0 := by
    simp [Learning.residual,remote (show 1 ≤ dist c p by rw [dist_comm];linarith)]
  have he' : Learning.residual (node p) (node c) u 0 p = u := by simp [Learning.residual]
  rw [hc',add_zero] at hc
  rw [he'] at he
  have hv' : fraction A P g = (g true)^2/‖g‖^2 := by simp [fraction,energy]
  refine ⟨hx',by simp [hl],hb',hpd,hg,hr,hv.trans hh,?_,?_,hc,he,hf',?_,?_,?_,?_,?_⟩
  · rw [hv,hg,hv',mul_div_mul_left _ _ (ne_of_gt (show 0 < α from hα))]
  · rw [hv',energy];exact hf
  · unfold T'
    rw [hi p (by linarith)]
    exact he
  · intro z hz hw
    unfold T';rw [hi z hw]
    simpa using (ho z hz hw).1
  · intro i
    cases i
    · simp [hu,hl];exact hta
    simp only [PiLp.sub_apply,hy,hy',sub_self,abs_zero]
    rw [PiLp.add_apply,hx] at hd
    rw [show u true - -2*s = s+u true+s by ring]
    exact ⟨by linarith [abs_add_le (s+u true) s],by norm_num⟩
  · intro r hr'
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hx,hy,hy']
    rw [show s + r * (-2*s) = (1-2*r)*s by ring,abs_mul,hs,mul_one]
    exact ⟨abs_le.mpr ⟨by linarith [hr'.2],by linarith [hr'.1]⟩,
      abs_le.mpr ⟨by linarith [hr'.2],by linarith [hr'.1]⟩⟩
  intro D h t r
  simp [behaviour,hl]

end RenewableSelfRevision.Recovery
