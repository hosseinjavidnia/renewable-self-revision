import RenewableSelfRevision.Recovery.Extras
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Design
open Pace
variable {η u z : ℝ} {M H : ℕ}

structure Calendar (H M : ℕ) (η ε τ u : ℝ) where
  budget : ℝ
  e : ℝ
  level : ℝ
  repeats : ℕ
  tests : ℕ
  period : ℝ
  view : ℝ
  hazard : ℝ
  pilot : ℕ
  v : ℕ
  risk : Risk H M budget ε e level
  hbudget : budget ∈ Ioo (0:ℝ) 0.001
  both : budget+budget < η
  retry : (0.51:ℝ)^repeats < 0.001
  study : Setup tests e level τ
  price : 0 < hazard ∧ 0 < view ∧ view < period ∧
    exp (-(hazard*period)) ∈ Ioo (0.84:ℝ) 0.86 ∧ 1-e/128 < exp (-(hazard*view))
  veto : 0 < pilot ∧ exp (-(pilot*0.75^2/2)) < e/16
  window : let t := (1:ℝ)/(v:ℝ)^2
    0 < t ∧ Forecast.request t (0.0001*t*u) u

/-- Only per-use counts constrain T. The counts, including both trial
programs and a fresh two-sided probe, precede the choice of T. -/
theorem plan (H M : ℕ) (hη : 0 < η) (he : 0 < ε) (τ : ℝ)
    (hu : 0 < u) (hz : 0 < z)
    (latency : ℕ → ℕ → ℕ → ℝ) :
    ∃ c : Calendar H M η ε τ u, latency c.pilot c.v c.tests < c.study.T ∧
      radius c.level c.tests < z ∧ ∃ N : ℕ, c.tests = N^2 := by
  obtain ⟨η',e,α,hb,hb',hs,l,hl⟩ := divided H M hη he
  obtain ⟨k,hk,hg⟩ := Contact.high hs.amount.1
  obtain ⟨v,hv⟩ := (Forecast.one_time hu).exists
  obtain ⟨j,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    (Hardware.Trial.enough hs.amount.1)).exists
  obtain ⟨a,ha⟩ := Gauge.standard
  have ha' := ha.1
  have hα : α ∈ Ioc (0:ℝ) 1 := ⟨hs.level.1,by linarith [hs.level.2,hs.amount.2]⟩
  let δ := min e (min z (0.002*(a:ℝ)))
  have hδ : 0 < δ := by have hp := hs.amount.1;unfold δ;positivity
  obtain ⟨N,hn,hr,hw⟩ := (Calibration.counts τ hα hδ).exists
  obtain ⟨hf,hh⟩ := lt_min_iff.mp hw
  obtain ⟨hz',hx⟩ := lt_min_iff.mp (lt_min_iff.mp hh).2
  have hp : precise τ α e (N^2) := ⟨hn.1,hn.2.1,hn.2.2.trans_le
    (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))⟩
  obtain ⟨T,m,_,_,_,ht,hf',hm,hd,_⟩ := Stage.session hs.amount hz 1 1 1 (by decide)
    (by decide) (latency j v (N^2))
  obtain ⟨r,s,ht'⟩ := Hardware.Trial.prices hs.amount.1 (by norm_num : (0:ℝ) < 1)
  let c : Calendar H M η ε τ u :=
    ⟨η',e,α,l,N^2,1,s,r,j,v,hs,hb,hb',hl,
     ⟨T,m,k,hk,hg,ht,hm,hd,hs.amount,hs.level,hp,a,ha,hx,hf,hr⟩,
     ht',⟨h₁,h₂⟩,hv⟩
  exact ⟨c,hf',hz',N,rfl⟩

namespace Calendar

variable (c : Calendar H M η ε τ u)
def fee : Guard → ℝ
  | .live => exp (-(c.hazard*c.view))
  | _ => 1

theorem charges (g : Guard) : c.fee g ∈ Icc (1-c.e/128) 1 := by
  obtain ⟨ha,hv,_,_,hh⟩ := c.price
  have ht : (1:ℝ) ∈ Icc (1-c.e/128) 1 := ⟨by linarith [c.study.he.1],le_rfl⟩
  cases g <;>first | exact ht | exact ⟨hh.le,exp_le_one_iff.mpr (by nlinarith)⟩

theorem conduct (hz : 0 < z) {P : Type*} [Finite P] (ρ D t : P → ℝ)
    (hρ : ∀ i, 0 < ρ i) (ht : ∀ i, 0 < t i)
    (count : Counts c.tests) :
    ∃ a r, a ∈ Ioo (0:ℝ) z ∧ 0 < r ∧
    (∀ i, 2 * ((1-exp (-(a*D i)))/(exp (-(a*D i))*ρ i)) < t i) ∧
    ∃ device : ∀ i, Desk i c.tests c.e c.level τ, ∀ i,
      let d := device i
      d.panel = panel i c.study.m ∧ d.final = duty i c.study.m c.study.T c.study.k ∧
      (∀ g, d.clocks g = schedule count c.study.T c.study.m a r g*c.fee g) ∧
      d.pilot = (fun j => chain r count.width (count.tests j)) ∧
      d.socket true = race c.study.k ∧ d.socket false = race 0.00045 ∧
      d.lossRatio = c.study.tip i ∧ d.Socket ∧
      Horizon.rate i-c.e ≤ d.top ∧ d.top ≤ Horizon.rate i := by
  have hu : 0 < c.e/64/count.duration :=
    div_pos (div_pos c.study.he.1 (by norm_num)) count.hd
  obtain ⟨a,⟨ha,h⟩,hh⟩ := Prefix.switch_last ρ D t hρ ht (lt_min hz hu)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨r,hr,hf⟩ := (finish c.study count c.fee c.charges ha ((lt_div_iff₀ count.hd).mp h₂)).exists
  exact ⟨a,r,⟨ha,h₁⟩,hr,hh,hf⟩

end Calendar
end Design
end Tape
end RenewableSelfRevision.Recovery
