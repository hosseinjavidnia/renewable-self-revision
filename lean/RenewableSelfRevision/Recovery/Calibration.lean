import RenewableSelfRevision.Recovery.Likelihood
import RenewableSelfRevision.Learning.Precision
import RenewableSelfRevision.Learning.Difference
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Calibration
open RenewableSelfRevision.JointLearning

theorem gaps (hc : C ∈ survival i) :
    1-stable i C < 0.18 ∧ 1-agree i C < 0.18 ∧ 0.24 < 1-oppose i C ∧
    (i = .exchange → 0.94 < 1-oppose i C) := by
  obtain ⟨hl,_,_,hu,_,_,he⟩ := tests hc
  have hh : 0.97 < stable i C := (limits hc).elim And.left (fun h => by rw [h];norm_num)
  exact ⟨by linarith,by linarith,by linarith,fun hi => by linarith [(he hi).2]⟩

theorem diagnose (hc : C ∈ survival i) {a b x y r : ℝ}
    (ha : |a-agree i C| ≤ 0.035) (hb : |b-oppose i C| ≤ 0.035)
    (hx : x ≤ 1 - agree i C + 0.009)
    (hy : y ≥ 1 - oppose i C - 0.009)
    (hr : r ∈ Icc (0:ℝ) 0.009) :
    b < a ∧ x+r < 0.20 ∧ 0.20 < y+r := by
  obtain ⟨_,_,_,_,h,_,_⟩ := tests hc
  obtain ⟨_,h1,h2,_⟩ := gaps hc
  exact ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hb).2],
    by linarith [hr.2],by linarith [hr.1]⟩

theorem counts (τ : ℝ) (ha : α ∈ Ioc (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      precise τ α ε (n^2) ∧ rad α ((n^2:ℕ):ℝ) < 0.009 ∧
      radius α ((n^2:ℕ):ℝ) < min 0.009 ε := by
  have ht : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  exact ht.eventually ((finite τ α he).and
    (((rad_zero ha.1).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.009))).and
      ((radius_tends ha.1 ha.2).eventually (gt_mem_nhds (show (0:ℝ) < min 0.009 ε
        by positivity)))))

theorem choose {M d : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ h ξ : ℚ, (h:ℝ) ∈ Ioo (0:ℝ) d ∧ M*h^2/6 < ε/4 ∧
    (0:ℝ) < ξ ∧ (ξ:ℝ) < (h:ℝ)*ε/16 := by
  have hh : ContinuousAt (fun h : ℝ => M*h^2/6) 0 := by fun_prop
  have hm := hh.eventually_lt (continuousAt_const (y:=ε/4)) (by simp;positivity)
  obtain ⟨u,hu,hi⟩ := Metric.eventually_nhds_iff.mp hm
  obtain ⟨h,h₀,h₁⟩ := exists_rat_btwn (lt_min hu hd)
  obtain ⟨ξ,he',hh'⟩ := exists_rat_btwn (show (0:ℝ) < (h:ℝ)*ε/16 by positivity)
  have hm₁ : dist (h:ℝ) 0 < u := by rw [Real.dist_eq,sub_zero,abs_of_pos h₀];exact (lt_min_iff.mp h₁).1
  exact ⟨h,ξ,⟨h₀,(lt_min_iff.mp h₁).2⟩,hi hm₁,he',hh'⟩

theorem difference {f : ℝ → ℝ} {M h ξ x y a b : ℝ}
    (he : 0 < ε) (hh : 0 < h) (hm : M*h^2/6 < ε/4) (hx : ξ < h*ε/16)
    (hf : ContDiff ℝ 3 f) (hd : ∀ t ∈ Icc (-h) h, |iteratedDeriv 3 f t| ≤ M)
    (hp : |a-f h| ≤ ξ) (hq : |b-f (-h)| ≤ ξ)
    (ha : |x-a| ≤ ξ) (hb : |y-b| ≤ ξ) :
    2*|(x-y)/(2*h)-deriv f 0| < ε := by
  have hh' : 2*(1:ℝ)*(ξ/2) = ξ := by ring
  have hh₁ := paid_difference hh hf hd hp hq (V:=1) (r:=ξ/2)
    (by rw [hh'];exact ha) (by rw [hh'];exact hb) (xp:=x) (xm:=y)
  rw [hh'] at hh₁
  linarith [(div_lt_iff₀ hh).mpr (show ξ < ε/16 * h by linarith),
    (div_lt_iff₀ (by positivity : 0 < 2*h)).mpr (show ξ+ξ < ε/16*(2*h) by linarith)]

theorem polarity {a b x y H L : ℝ}
    (hc : 0.999 < C) (hh : 0.999 < H) (hl : L < 0.00045)
    (hd : a-b = C * Formation.race 50 * (H-L) * (Formation.race 5 - Formation.race 3) / 2)
    (hx : |x-a| ≤ 0.002+0.005) (hy : |y-b| ≤ 0.002+0.005) :
    y < x := by linarith [(Formation.polarity hc hh hl).2,(abs_le.mp hx).1,(abs_le.mp hy).2]

end Calibration
end RenewableSelfRevision.Recovery
