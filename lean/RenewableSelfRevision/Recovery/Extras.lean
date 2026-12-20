import RenewableSelfRevision.Recovery.Risk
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

theorem guards {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 0.0000001)
    {x y : ℝ} (hx : x ∈ Icc (1-b/64) 1) (hy : y ∈ Icc (1-b/128) 1) :
    x*y ∈ Icc (1-b/32) 1 := by
  have hh : 0 ≤ x := by linarith [hb.2,hx.1]
  have hl : 0 ≤ y := by linarith [hb.2,hy.1]
  exact ⟨le_trans (by nlinarith [hb.1])
    (mul_le_mul hx.1 hy.1 (by linarith [hb.2]) hh),mul_le_one₀ hx.2 hl hy.2⟩

theorem finish (h : Setup n ε α τ) (c : Counts n)
    (fee : Guard → ℝ) (hf : ∀ g, fee g ∈ Icc (1-ε/128) 1)
    {a : ℝ} (ha : 0 < a) (hd : a*c.duration < ε/64) :
    ∀ᶠ r in atTop, 0 < r ∧ ∃ device : ∀ i, Desk i n ε α τ,
    ∀ i, let d := device i
    d.panel = panel i h.m ∧ d.final = duty i h.m h.T h.k ∧
    (∀ g, d.clocks g = schedule c h.T h.m a r g*fee g) ∧
    d.pilot = (fun j => chain r c.width (c.tests j)) ∧
    d.socket true = race h.k ∧ d.socket false = race 0.00045 ∧
    d.lossRatio = h.tip i ∧ d.Socket ∧
    Horizon.rate i-ε ≤ d.top ∧ d.top ≤ Horizon.rate i := by
  filter_upwards [h.issue c ha (by linarith [h.he.1]),speed c (half_pos h.he.1)]
    with r hr hs
  obtain ⟨hr,dev,he⟩ := hr
  have hc : ∀ g, schedule c h.T h.m a r g ∈ Icc (1-ε/64) 1 := by
    have hh : exp (-(h.m*h.T)) ∈ Icc (1-ε/64) 1 :=
      ⟨by linarith [add_one_le_exp (-(h.m*h.T)),h.dose.2],
        exp_le_one_iff.mpr (by linarith [h.dose.1,h.he.1])⟩
    have hu : exp (-(a*c.duration)) ∈ Icc (1-ε/64) 1 :=
      ⟨by linarith [add_one_le_exp (-(a*c.duration))],
        exp_le_one_iff.mpr (by nlinarith [c.hd])⟩
    have hs' (g : Guard) : chain r c.width (c.jobs g) ∈ Icc (1-ε/64) 1 :=
      ⟨by linarith [(hs.2.1 g).1],(hs.2.1 g).2⟩
    intro g
    cases g <;>first | exact hh | exact hu | exact hs' _
  let device := fun i => { dev i with
      clocks := fun g => schedule c h.T h.m a r g*fee g
      clock := fun g => guards h.he (hc g) (hf g) }
  refine ⟨hr,device,fun i => ?_⟩
  obtain ⟨hp,hu,_,hp',hh,hl,hg⟩ := he i
  have hx : (device i).Socket := by
    constructor
    · intro hi
      change (dev i).lossRatio ≤ _
      rw [hg,hi,Setup.tip]
      exact (div_le_iff₀ (by linarith [h.fast_lower])).mpr (by linarith [h.fast_lower,Contact.low.2])
    intro _
    exact Contact.low.1.le.trans_eq hl.symm
  have hz : (device i).top = i.compulsory*duty i h.m h.T h.k :=
    congrArg (i.compulsory*·) hu
  exact ⟨hp,hu,fun _ => rfl,hp',hh,hl,hg,hx,by rw [hz];exact Horizon.cap h i⟩

end Design
end Tape
end RenewableSelfRevision.Recovery
