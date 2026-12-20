import RenewableSelfRevision.Recovery.Tangent
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Latches RenewableSelfRevision.JointLearning
namespace Forecast
variable {B : Tank} {d g α β s t : ℝ}

def request (t G m : ℝ) :=
  ∀ (B : Tank) (d p g u s : ℝ) (L : Fin 4 → ℝ), Allowed B d p → g ∈ Icc (0:ℝ) 1 →
    u ∈ Icc m 1 → |s| = 1 →
    (∀ i, 0 ≤ mixedBase B 50 4 1 d g t 1 p i-L i ∧
      mixedBase B 50 4 1 d g t 1 p i-L i ≤ t^2) →
    let q := shortfall (start (env B d p)) L
    let r := plane B d p g t u L
    (0 < q 0 ∧ 0 < q 1 ∧ q 2 = 0 ∧ 0 < q 3) ∧
    G < r 1 0 ∧ G < s*r 0 s ∧ r 1 0 < 0.03*(s*r 0 s)

theorem one_time {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop,
      let t := (1:ℝ)/(n:ℝ)^2
      0 < t ∧ request t (0.0001*t*m) m := by
  obtain ⟨C,hC,h⟩ := forecast
  have hh : Tendsto (fun v : ℝ => (3*C+2)*Scaling.forecast v) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp Tank.window).1.const_mul (3*C+2)
  have he : Tendsto (fun v : ℝ => (C+1)*Scaling.forecast v) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp Tank.window).1.const_mul (C+1)
  apply tendsto_natCast_atTop_atTop.eventually
    (p:=fun v : ℝ => 0 < Scaling.forecast v ∧
      request (Scaling.forecast v) (0.0001*Scaling.forecast v*m) m)
  filter_upwards [h,hh.eventually (gt_mem_nhds (show (0:ℝ) < 0.00005*m by positivity)),
    he.eventually (gt_mem_nhds (show (0:ℝ) < 0.5 by norm_num)),
    eventually_gt_atTop 0] with v hv h₁ h₂ hv'
  let t := Scaling.forecast v
  have ht : 0 < t := by unfold t Scaling.forecast;positivity
  refine ⟨ht,?_⟩
  intro B d p g u s L ha hg hu hs hl q r
  let X := env B d p
  let F := t*(u/baseMass X)
  have hscale : t*(m/10) ≤ F := by
    have hl := (bands ha).2.2.2.2.2
    exact mul_le_mul_of_nonneg_left (le_trans
      (div_le_div_of_nonneg_left hm.le (by linarith [hl.1] : 0 < baseMass X) hl.2.le)
      (div_le_div_of_nonneg_right hu.1 (by linarith [hl.1]))) ht.le
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hscale
  have hx : (3*C+2)*t^2 < 0.0005*F := by
    have hy : (3*C+2)*t < 0.00005*m := h₁
    linarith [mul_lt_mul_of_pos_right hy ht]
  obtain ⟨h0,h1,h2⟩ := normalized ha ht hC h₂ ⟨hm.le.trans hu.1,hu.2⟩ hs
    (fun a b ha' hb => hv B _ _ _ a b ha hg ha' hb) hl
  obtain ⟨_,hw,_,_,hd,_⟩ := bands ha
  obtain ⟨h3,h4,h5⟩ := signs ha.high hw hd.1 hF hx h1 h2
  have hb : 0.0001 * Scaling.forecast v * m ≤ 0.001 * F :=
    by change 0.0001 * t * m ≤ _;linarith
  exact ⟨h0,hb.trans_lt h3,hb.trans_lt ((show 0.001*F < 0.24*F by linarith).trans h4),h5⟩

end Forecast
end RenewableSelfRevision.Recovery
