import RenewableSelfRevision.Recovery.Contact
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Funding
open RenewableSelfRevision.Exchange
variable {η τ : ℝ}

/-- Select all counts and the clock before increasing controller and
working capacity. The private counts depend on the paid operating clock
but the period does not depend on private, one-time acquisition. -/
theorem staged {α u z : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.0000001)
    (hu : 0 < u) (ha : α ∈ Ioc (0:ℝ) 1) (hz : 0 < z)
    (latency : ℕ → ℝ) (cost : ℕ → ℕ → ℕ)
    (price degree : ℕ) :
    ∃ k : ℝ, ∃ v n : ℕ, ∃ T m : ℝ, ∃ l K : ℕ,
      let t := (1:ℝ)/(v:ℝ)^2
      let g := min (0.0001*t*u) (0.049*(ε/128)*u)
      let h := min (g/10) (deriv (cover m 1 1 10) 0)
      let W := (Sizing.tank K).W
      0.00045 < k ∧ race k ∈ Ioo (1-ε/8) 1 ∧
      0 < t ∧ Forecast.request t (0.0001*t*u) u ∧
      0 < g ∧ precise τ α ε n ∧ JointLearning.rad α n < 0.009 ∧
      radius α n < min 0.009 z ∧
      2 < T ∧ latency n < T ∧ 0 < m ∧ m*T ∈ Ioo (ε/128) (ε/64) ∧
      0 < h ∧ radius α l < min h z ∧
      cost n l+price*(1+Sizing.bits (W+1))^degree < K ∧
      25*K < W ∧ capacity K ≤ W ∧ (W+2)%1000 = 0 := by
  obtain ⟨k,hk,hk'⟩ := Contact.high he.1
  obtain ⟨v,hv,hv'⟩ := (Forecast.one_time hu).exists
  obtain ⟨n,hn,hr,hw⟩ := (Calibration.counts τ ha (lt_min he.1 hz)).exists
  have hn' : precise τ α ε (n^2) := ⟨hn.1,hn.2.1,hn.2.2.trans_le
    (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))⟩
  have hw' : radius α ((n^2:ℕ):ℝ) < min 0.009 z :=
    hw.trans_le (min_le_min le_rfl (min_le_right ..))
  obtain ⟨T,m,_,_,_,hT,hf,hm,hmt,_⟩ := Stage.session he hz 1 1 1
    (by decide) (by decide) (latency (n^2))
  have hd := ((Stage.clocks he hT hm hmt).2.2.2.2.2 1 ⟨zero_le_one,le_rfl⟩).2.2
  let t := (1:ℝ)/(v:ℝ)^2
  let g := min (0.0001*t*u) (0.049*(ε/128)*u)
  let h := min (g/10) (deriv (cover m 1 1 10) 0)
  have hg : 0 < g := by
    have ht : 0 < t := hv
    have hh := he.1
    unfold g;positivity
  have hh : 0 < h := lt_min (by positivity) (by linarith)
  obtain ⟨l,hl⟩ := ((radius_tends ha.1 ha.2).eventually (gt_mem_nhds (lt_min hh hz))).exists
  obtain ⟨K,hK,hs⟩ := Sizing.choose (cost (n^2) l) price degree
  refine ⟨k,v,n^2,T,m,l,K,hk,hk',hv,hv',hg,hn',hr,hw',hT,hf,hm,hmt,hh,hl,hK,hs,
    (Sizing.spanning (d:=0) (p:=1) K (by constructor <;>norm_num)
      (by constructor <;>norm_num)).2.1,?_⟩
  unfold Sizing.tank;simp only;omega

/-- After fixing W and the finite cap of each subroutine, choose the
remaining rates, including a positive switching rate valid for every
eligible observation at once. -/
theorem finish {ι : Type*} [Finite ι] (l D t : ι → ℝ)
    (hl : ∀ i, 0 < l i) (ht : ∀ i, 0 < t i)
    {window z : ℝ} (he : 0 < ε) (hw : 0 < window) (hz : 0 < z)
    (N J A : ℕ) (hJ : 0 < J) (hA : 0 < A) :
    ∃ a s d r : ℝ, a ∈ Ioo (0:ℝ) ε ∧
      (∀ i, 2 * ((1-exp (-(a*D i)))/(exp (-(a*D i))*l i)) < t i) ∧
      0 < s ∧ N*s < window/2 ∧ 0 < d ∧ d*window < z/2 ∧
      0 < r ∧ J*A*exp (-(r*window/A)) < z/2 := by
  obtain ⟨a,ha,hl'⟩ := Prefix.switch_last l D t hl ht he
  obtain ⟨s,d,_,hs,hd,_,hs',hd',_⟩ := Hardware.Lane.timed hw hz he N
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((A:ℝ)*log (2*J*A/z)/window))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  exact ⟨a,s,d,r,ha,hl',hs,hs',hd,hd',hr₁,Hardware.Lane.fill_rate hz hw hA hJ hr₂⟩

end Funding
end RenewableSelfRevision.Recovery
