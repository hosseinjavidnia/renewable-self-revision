import RenewableSelfRevision.Recovery.Runtime
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape

namespace Pace
variable {T m D a t k r : ℝ}

/-- n consecutive groups with positive work and duration t per group.
Here the preparation clocks occupy disjoint prescribed slots. -/
def chain (r t : ℝ) (n : ℕ) := (1-exp (-(r*t)))^n
theorem eventual (ht : 0 < t) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ r in atTop, chain r t n ∈ Ioc (1-ε) 1 := by
  have hh : Tendsto (fun r : ℝ => exp (-(r*t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ht)
  have hl : Tendsto (fun r => chain r t n) atTop (𝓝 1) := by
    simpa [chain] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hh).pow n
  filter_upwards [hl.eventually (lt_mem_nhds (by linarith : 1-ε < 1)),
    eventually_gt_atTop 0] with r h hr
  refine ⟨h,pow_le_one₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) ?_⟩
  exact sub_le_self _ (exp_pos _).le

structure Counts (n : ℕ) where
  jobs : Guard → ℕ
  tests : Fin n → ℕ
  width : ℝ
  duration : ℝ
  hw : 0 < width
  hd : 0 < duration

def schedule (c : Counts n) (T m a r : ℝ) : Guard → ℝ
  | .live => exp (-(m*T))
  | .quiet => exp (-(a*c.duration))
  | g => chain r c.width (c.jobs g)

theorem speed (c : Counts n) (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, 0 < r ∧
      (∀ g, chain r c.width (c.jobs g) ∈ Ioc (1-ε/32) 1) ∧
      (∀ j, chain r c.width (c.tests j) ∈ Ioc (1-ε/(32*(n+1))) 1) :=
  (eventually_gt_atTop _).and ((eventually_all.mpr fun g =>
    eventual c.hw (by positivity) (c.jobs g)).and (eventually_all.mpr fun j =>
    eventual c.hw (by positivity) (c.tests j)))

theorem alive (c : Counts n)
    (ht : m*T ∈ Ioo (ε/128) (ε/64)) (he : 0 < ε) (ha : 0 < a)
    (hd : a*c.duration < ε/32)
    (hh : ∀ g, chain r c.width (c.jobs g) ∈ Ioc (1-ε/32) 1) :
    ∀ g, schedule c T m a r g ∈ Icc (1-ε/32) 1 := by
  have hz : exp (-(m*T)) ∈ Icc (1-ε/32) 1 := by
    exact ⟨by linarith [ht.2,add_one_le_exp (-(m*T))],exp_le_one_iff.mpr (by linarith [ht.1])⟩
  have hu : exp (-(a*c.duration)) ∈ Icc (1-ε/32) 1 := by
    exact ⟨by linarith [add_one_le_exp (-(a*c.duration))],
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ha c.hd).le)⟩
  intro g
  cases g <;>first | exact hz | exact hu | exact Ioc_subset_Icc_self (hh _)

def panel : Plant → ℝ → ℝ
  | .catalyst,m => exp (-(m*2))
  | .exchange,m => Exchange.cover m 1 1 10 0
def duty : Plant → ℝ → ℝ → ℝ → ℝ
  | .catalyst,m,_,k => panel .catalyst m * race k
  | .exchange,m,T,_ => Exchange.cover m T 1 10 0

theorem health (i : Plant)
    (he : ε ∈ Ioc (0:ℝ) 0.0000001) (hm : 0 < m) (hT : 2 < T)
    (ht : m*T ∈ Ioo (ε/128) (ε/64))
    (hk : race k ∈ Ioo (1-ε/8) 1) :
    panel i m ∈ survival i ∧ duty i m T k ∈ survival i := by
  cases i with
  | exchange =>
    obtain ⟨_,_,_,hl,_,hf⟩ := Stage.clocks he hT hm ht
    exact ⟨(hf 1 ⟨zero_le_one,le_rfl⟩).1,hl⟩
  | catalyst =>
    have hc : panel .catalyst m ∈ Ioc (0.99999:ℝ) 1 :=
      ⟨by unfold panel;linarith [add_one_le_exp (-(m*2)),ht.2,he.2,mul_lt_mul_of_pos_left hT hm],
       exp_le_one_iff.mpr (by linarith)⟩
    have hg : 0.99999 < race k := by linarith [hk.1,he.2]
    exact ⟨⟨by linarith [hc.1],hc.2⟩,lt_of_lt_of_le (by norm_num)
      (mul_le_mul hc.1.le hg.le (by norm_num) (by linarith [hc.1])),
      mul_le_one₀ hc.2 (by linarith) hk.2.le⟩

end Pace
end Tape
end RenewableSelfRevision.Recovery
