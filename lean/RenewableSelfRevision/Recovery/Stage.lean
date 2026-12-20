import RenewableSelfRevision.Recovery.Sizing
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Stage

open RenewableSelfRevision.Exchange
variable {T m z : ℝ}

theorem clocks (he : ε ∈ Ioc (0:ℝ) 0.0000001) (hT : 2 < T) (hm : 0 < m)
    (ht : m*T ∈ Ioo (ε/128) (ε/64)) :
    0.999 < exp (-(m*T)) ∧ exp (-(m*T)) < Spending.cap ε ∧
    factor m (T+T) 1 10 = exp (-(m*T))*cover m T 1 10 0 ∧
    cover m T 1 10 0 ∈ survival .exchange ∧
    deriv (cover m T 1 10) 0 / cover m T 1 10 0 ∈ Ioc (ε/128) 0.0012 ∧
    ∀ l ∈ Icc (0:ℝ) 1, cover m l 1 10 0 ∈ survival .exchange ∧
      0.27 < 2 * cover m l 1 10 0 * (0.95 * 0.05 * log 19) ∧
      0 < 2 * deriv (cover m l 1 10) 0 := by
  obtain ⟨ha,hb,hc,hd,hf⟩ := post_strobe hT hm (by linarith [he.2]) ht.1 ht.2
  have hh : exp (-(ε/128)) < Spending.cap ε := by
    rw [exp_neg,inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
    have hs : 0 < Spending.cap ε := by unfold Spending.cap;linarith [he.2]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hs.le)
    unfold Spending.cap
    nlinarith [he.1,he.2]
  refine ⟨by linarith [ht.2,he.2,add_one_le_exp (-(m*T))],
    (exp_lt_exp.mpr (neg_lt_neg ht.1)).trans hh,ha,⟨by linarith,hc.le⟩,⟨hd,hf⟩,?_⟩
  intro l hl
  obtain ⟨h₁,h₂,h₃,_⟩ := covered hm hl.1 (by
    linarith [mul_lt_mul_of_pos_left (show l+1 < T by linarith [hl.2]) hm,ht.2,he.2])
  refine ⟨⟨by linarith,h₂.le⟩,?_,?_⟩
  · have hg := mul_le_mul h₁.le Hardware.Threat.slope.le (by norm_num) (by linarith)
    linarith
  linarith [(lt_div_iff₀ (by linarith : 0 < cover m l 1 10 0)).mp h₃]

theorem session (he : ε ∈ Ioc (0:ℝ) 0.0000001)
    (hz : 0 < z) (N J A : ℕ) (hJ : 0 < J) (hA : 0 < A) (f : ℝ) :
    ∃ T m step leak r : ℝ, 2 < T ∧ f < T ∧ 0 < m ∧ m*T ∈ Ioo (ε/128) (ε/64) ∧
      0 < step ∧ N*step < T/2 ∧ 0 < leak ∧ leak*T < z/2 ∧ 0 < r ∧
      A*log (2*J*A/z)/T < r ∧ J*A*exp (-(r*T/A)) < z/2 := by
  obtain ⟨T,ht⟩ := exists_gt (max 2 f)
  obtain ⟨hT,hf⟩ := max_lt_iff.mp ht
  have h : 0 < T := by linarith
  obtain ⟨u,v,m,hu,hv,hm,hu',hv',hm'⟩ := Hardware.Lane.timed h hz he.1 N
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((A:ℝ)*log (2*J*A/z)/T))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  exact ⟨T,m,u,v,r,hT,hf,hm,hm',hu,hu',hv,hv',hr₁,hr₂,
    Hardware.Lane.fill_rate hz h hA hJ hr₂⟩

theorem serial (d t u : ℝ) :
    exp (-(d*t))*exp (-(d*u)) = exp (-(d*(t+u))) := by rw [←exp_add];ring_nf

end Stage
end RenewableSelfRevision.Recovery
