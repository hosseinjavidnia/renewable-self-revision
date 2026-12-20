import RenewableSelfRevision.Recovery.Division
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open Outcome
variable (s : Bool) (R : Bool → d.Ω → Path n)


def override (p : Bool) (w : d.Ω) :=
  match i with
  | .catalyst => p && d.spare b w && d.ok b stage w && d.ok b mount w
  | .exchange => false

def endpoint (b : Bool) (write replace : Bool) (w : d.Ω) :=
  d.best b w ∧ (write = b ∨ d.other b w) ∧
   (i = .catalyst → d.override b replace w = b ∨ d.cold b w)

/- Treat any missed physical guard or switch as potentially favourable
to the competitor. A funded close is at most an endpoint success. -/
def Allowed (b : Bool) (write replace : Bool) (E : Bool → Set d.Ω) :=
  ∀ w ∈ d.cell s R b b ∩ E b, w ∉ d.incident b → d.endpoint b write replace w

theorem ceiling (E : Bool → Set d.Ω) (F : Set d.Ω)
    (h : ∀ w ∈ d.cell s R b b ∩ E b, w ∉ d.incident b → w ∈ F) :
    d.score s R b E * (1-ε) ≤ d.μ.real F + 2*ε := by
  have hh : d.cell s R b b ∩ E b ⊆ F ∪ d.incident b :=
    fun w hw => or_iff_not_imp_right.mpr (h w hw)
  have he := (measureReal_mono (μ:=d.μ) hh).trans (measureReal_union_le ..)
  have hi := measureReal_mono (μ:=d.μ) (inter_subset_left (s:=d.cell s R (!b) b) (t:=E (!b)))
  rw [score]
  refine le_trans (mul_le_mul_of_nonneg_left (d.reach b s R).1.1
    (div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (d.reach b s R).2.1.le)) ?_
  rw [div_mul_cancel₀ _ (d.reach b s R).2.1.ne']
  linarith [d.margin b,(d.signal_mass b s R).2]

theorem wrong_write {w p : Bool} (E : Bool → Set d.Ω)
    (h : d.Allowed s R b w p E) (hw : w ≠ b) :
    d.score s R b E < Hardware.Decision.maxOther i := by
  have hh := d.ceiling b s R E (d.off b) (fun z hz ha =>
    ⟨(h z hz ha).1,(h z hz ha).2.1.resolve_left hw⟩)
  rw [←mul_lt_mul_iff_left₀ (show 0 < 1-ε by linarith [d.small.2])]
  refine hh.trans_lt (lt_of_le_of_lt (add_le_add_right (d.detent b) _) ?_)
  cases i <;>norm_num [Hardware.Decision.maxOther,wrongCap] <;>linarith [d.small.2]

theorem no_tip (hi : i = .catalyst) (hc : d.lossRatio ≤ 0.001)
    (w : Bool) (E : Bool → Set d.Ω) (h : d.Allowed s R true w false E) :
    d.score s R true E < 0.01 := by
  have hh := d.ceiling true s R E (d.low true) (fun z hz ha =>
    ((h z hz ha).2.2 hi).resolve_left (by simp [override,hi]))
  rw [(d.independent true).2.2.1] at hh
  rw [←mul_lt_mul_iff_left₀ (show 0 < 1-ε by linarith [d.small.2])]
  linarith [d.small.2]

theorem old (E : Bool → Set d.Ω) (replace : Bool → d.Ω → Bool)
    (h : ∀ b, E b ⊆ {w | d.endpoint b false (replace b w) w} ∪ d.incident b) :
    d.μ.real (E true) ≤ wrongCap i+ε ∧
    (d.μ.real (E false)+d.μ.real (E true))/2 ≤ i.locked := by
  have ht : E true ⊆ d.off true ∪ d.incident true := by
    intro w hw
    exact (h true hw).imp (fun he => ⟨he.1,he.2.1.resolve_left Bool.false_ne_true⟩) id
  have hs : E false ⊆ d.matchRace false ∪ d.incident false :=
    fun _ hw => (h false hw).imp And.left id
  have hu := (measureReal_mono (μ:=d.μ) ht).trans ((measureReal_union_le ..).trans
    (add_le_add (d.detent true) (d.margin true)))
  have hv := (measureReal_mono (μ:=d.μ) hs).trans ((measureReal_union_le ..).trans
    (add_le_add (d.supported false).2 (d.margin false)))
  refine ⟨hu,?_⟩
  refine le_trans (div_le_div_of_nonneg_right (add_le_add hv hu) (by norm_num : (0:ℝ) ≤ 2)) ?_
  cases i <;>norm_num [Plant.compulsory,wrongCap,Plant.locked,lottery.1] <;>
    linarith [paired.2.1,d.small.2]

end Desk
end Tape
end RenewableSelfRevision.Recovery
