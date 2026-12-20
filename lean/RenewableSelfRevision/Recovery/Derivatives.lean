import RenewableSelfRevision.Recovery.Leaf
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Leaf
variable {x a b s : ℝ}

theorem sensitivity (hx : x ∈ Icc (3:ℝ) 5) :
    ∃ v ∈ Ioo (0.027:ℝ) 1, HasDerivAt race v x := by
  obtain ⟨hl,hu⟩ := hx
  have hh : 0 < x := by linarith
  have ha : HasDerivAt (fun t => t/(t+1)) (1/(x+1)^2) x := by
    convert (hasDerivAt_id x).div ((hasDerivAt_id x).add_const 1) (by simp;positivity) using 1
    simp
  have hb : HasDerivAt (fun t => 1-exp (-((t+1)*2))) (exp (-((x+1)*2))*2) x := by
    convert (((((hasDerivAt_id x).add_const 1).mul_const 2).neg).exp).const_sub 1 using 1
    simp
  refine ⟨_,?_,(ha.mul hb).congr_of_eventuallyEq ?_⟩
  · have he := (exp_le_exp.mpr (by linarith : -((x+1)*2) ≤ (-8:ℝ))).trans_lt exp8
    have hg : 1/36 ≤ 1/(x+1)^2 := by gcongr; nlinarith
    have hf : 1/(x+1)^2 ≤ 1/16 := by gcongr; nlinarith
    have hn : x/(x+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h₀ := mul_le_mul hg (show 1-0.00034 ≤ 1-exp (-((x+1)*2)) by linarith)
      (by norm_num) (by positivity)
    have h₁ := mul_le_mul hf (show 1-exp (-((x+1)*2)) ≤ 1 by linarith [exp_pos (-((x+1)*2))])
      (by linarith) (by norm_num)
    have h₂ := mul_le_mul hn (mul_le_mul_of_nonneg_right he.le (by norm_num : (0:ℝ)≤2))
      (by positivity) zero_le_one
    exact ⟨by linarith [show 0 < x/(x+1)*(exp (-((x+1)*2))*2) by positivity],by linarith⟩
  filter_upwards [lt_mem_nhds hh] with y hy
  exact repair_eq y 1 2 (by positivity)

theorem lottery_slope (hx : x ∈ Icc (-1:ℝ) 1) :
    0.139 < routing x * (1-routing x) * log 19 := by
  have hf (x y : ℝ) (h : x ≤ y) : routing x ≤ routing y := by
    unfold routing
    have hh := neg_le_neg h
    have hl := log_pos (by norm_num : (1:ℝ) < 19)
    gcongr
  have h₁ := lottery.2.symm.trans_le (hf _ _ hx.1)
  have h₂ := (hf _ _ hx.2).trans_eq lottery.1
  exact Hardware.Threat.slope.trans_le (mul_le_mul_of_nonneg_right (by nlinarith)
    (log_pos (by norm_num : (1:ℝ) < 19)).le)

def terminal (i : Plant) (a b s y : ℝ) : ℝ :=
  match i with
  | .catalyst => -1 + a*race (4-s*y) + b*race (4+s*y)
  | .exchange => -1 + a*routing (-(s*y)) + b*routing (s*y)

theorem direction (hs : |s|=1) (hx : |x| ≤ 1) (ha : 0.96 ≤ a)
    (hb : b ∈ Icc (0:ℝ) 0.011) :
    ∃ v, HasDerivAt (terminal i a b s) v x ∧ s*v < -0.014 := by
  have he : s^2 = 1 := by rw [←sq_abs,hs,one_pow]
  have hl := abs_le.mp (show |s*x| ≤ 1 by rw [abs_mul,hs,one_mul];exact hx)
  have hd := (hasDerivAt_id' x).const_mul s
  rw [mul_one] at hd
  cases i with
  | catalyst =>
    obtain ⟨v,hv,hv'⟩ := sensitivity (x:=4-s*x) ⟨by linarith [hl.2],by linarith [hl.1]⟩
    obtain ⟨u,hu,hu'⟩ := sensitivity (x:=4+s*x) ⟨by linarith [hl.1],by linarith [hl.2]⟩
    have h₁ := (hv'.comp x (hd.const_sub 4)).const_mul a
    have h₂ := (hu'.comp x (hd.const_add 4)).const_mul b
    refine ⟨_,(h₁.const_add (-1)).add h₂,?_⟩
    rw [show s * (a*(v*(-s)) + b*(u*s)) = (-a*v+b*u)*s^2 by ring,he,mul_one]
    linarith [mul_le_mul ha hv.1.le (by norm_num) (by linarith),
      mul_le_mul hb.2 hu.2.le (by linarith [hu.1]) (by norm_num)]
  | exchange =>
    have h₁ := ((Hardware.Threat.logistic (-(s*x))).comp x hd.neg).const_mul a
    have h₂ := ((Hardware.Threat.logistic (s*x)).comp x hd).const_mul b
    refine ⟨_,(h₁.const_add (-1)).add h₂,?_⟩
    let d (t : ℝ) := routing t*(1-routing t)*log 19
    have hh : d (-(s*x)) = d (s*x) := by
      have ht : routing (-(s*x)) = 1-routing (s*x) := by
        unfold routing
        rw [neg_neg,neg_mul,exp_neg]
        field_simp
        ring
      unfold d;rw [ht];ring
    change s*(a*(d (-(s*x))*(-s))+b*(d (s*x)*s)) < _
    rw [hh,show s*(a*(d (s*x)*(-s))+b*(d (s*x)*s)) =
      -(a-b)*d (s*x)*s^2 by ring,he,mul_one]
    have hv : 0.139 < d (s*x) := lottery_slope hl
    linarith [mul_le_mul (by linarith [hb.2] : 0.949 ≤ a-b)
      hv.le (by norm_num) (by linarith [hb.2])]


theorem weights (hp : p ∈ Icc (0.995:ℝ) 1) (hr : 0.995 ≤ C)
    (ha : p*C*0.999*race 50 ≤ a)
    (hb : b ∈ Icc (0:ℝ) ((1-p)*2)) :
    0.96 ≤ a ∧ b ∈ Icc (0:ℝ) 0.011 := by
  have hh := mul_le_mul hp.1 hr (by norm_num) (by linarith [hp.1])
  have hg := mul_le_mul (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 0.999))
    paired.2.2.2.2.le (by norm_num) (by linarith)
  exact ⟨by linarith,hb.1,by linarith [hp.1,hb.2]⟩

theorem path (hs : |s|=1) (ha : 0.96 ≤ a) (hb : b ∈ Icc (0:ℝ) 0.011)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ v, HasDerivAt (fun t => terminal i a b s (s+t*(-2*s))) v x ∧ 0.028 < v := by
  have hh : |s+x*(-2*s)| ≤ 1 := by
    rw [show s+x*(-2*s) = (1-2*x)*s by ring,abs_mul,hs,mul_one]
    exact abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  obtain ⟨v,hv,hv'⟩ := direction (i:=i) hs hh ha hb
  have hg := ((hasDerivAt_id' x).mul_const (-2*s)).const_add s
  rw [one_mul] at hg
  have hc := hv.comp x hg
  exact ⟨v*(-2*s),hc,by linarith⟩

end Leaf
end RenewableSelfRevision.Recovery
