import RenewableSelfRevision.Inspection.Fallback

/-! A choice of the actual serving constitution without an experiment
and an open-loop pulse after an informative physical preparation define
different comparators even when no diagnostic bit is read. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)


/-- r is the probability of choosing the alternate serving role, before
the fresh fair challenge. Both match and mismatch may face other losses. -/
theorem blind_chosen {r s t a : ℝ} (ha : a ≤ 0.001)
    (hs : s ≤ 1-r+r*0.001+a) (ht : t ≤ r+(1-r)*0.001+a) :
    (s+t)/2 < 0.51 := by
  linarith

theorem locked_experiment {Z : Type*} [MeasurableSpace Z] {d : Desk i n ε α τ}
    (L : ∀ b, d.Link b Z) (A : Bool → Set Z)
    (ha : ∀ b, ∀ z ∈ A b, z ∈ (L b).clean →
      d.best b ((L b).proj z) ∧ (b → d.other b ((L b).proj z))) :
    (L true).ν.real (A true) ≤ wrongCap i+2*ε ∧
    ((L false).ν.real (A false)+(L true).ν.real (A true))/2 ≤ i.locked := by
  have ht := ((L true).outside (A true) (d.off true) (fun z hz hn =>
    ⟨(ha true z hz hn).1,(ha true z hz hn).2 rfl⟩)).trans
      (add_le_add_right (d.detent true) _)
  have hs := ((L false).outside (A false) (d.matchRace false) (fun z hz hn =>
    (ha false z hz hn).1)).trans (add_le_add_right (d.supported false).2 _)
  refine ⟨ht,?_⟩
  refine le_trans (div_le_div_of_nonneg_right (add_le_add hs ht) (by norm_num : (0:ℝ) ≤ 2)) ?_
  cases i <;>norm_num [Plant.compulsory,wrongCap,Plant.locked,lottery.1] <;>
    linarith [paired.2.1,d.small.2]

section pulse
variable (c : Desk .catalyst n ε α τ)

/-- Ignore the report, leave the original detent fixed and always
request a pulse after the paid socket experiment. Count only clean
service. On a missed pulse the stimulating tip is the incumbent. -/
def blindPulse (v : Bool) :=
  {z | c.endpoint v false true z} \ c.incident v

theorem blind_pulse (hl : c.socket false ≤ 0.00045) :
    0.77 < (c.μ.real (c.blindPulse false) + c.μ.real (c.blindPulse true))/2 ∧
    (c.μ.real (c.blindPulse false) + c.μ.real (c.blindPulse true))/2 ≤ 0.779 := by
  have hh : c.matchRace false ⊆ c.blindPulse false ∪ (c.incident false ∪ c.filled false) := by
    intro w hw
    apply or_iff_not_imp_right.mpr
    intro he
    have hu : ¬c.spare false w := fun hu => he (Or.inr hu)
    exact ⟨⟨hw,Or.inl rfl,fun _ => Or.inl (by simp [override,hu])⟩,fun h => he (Or.inl h)⟩
  have hk : c.off true ⊆ c.blindPulse true ∪ c.incident true := by
    intro w hw
    apply or_iff_not_imp_right.mpr
    intro he
    have hg := (c.clean true he).1
    have hx : c.spare true w := by
      by_contra hn
      exact he (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl,hn⟩)))))
    exact ⟨⟨hw.1,Or.inr hw.2,fun _ => Or.inl (by simp [override,hx,hg])⟩,he⟩
  have ha := (measureReal_mono (μ:=c.μ) hh).trans (measureReal_union_le ..)
  have hb := (measureReal_mono (μ:=c.μ) hk).trans (measureReal_union_le ..)
  have hd := measureReal_union_le (μ:=c.μ) (c.incident false) (c.filled false)
  rw [(c.independent false).2.1] at hd
  rw [(c.independent false).1] at ha
  rw [(c.independent true).2.2.2.1] at hb
  have hu : 0.814 < c.top := lt_of_lt_of_le
    (by norm_num [Plant.ideal];linarith [paired.1]) (terminal_ok c.final_ok).1.1
  have hi : 0.898 < auxiliary .catalyst := by
    have hr := race_bounds (j:=5) (by norm_num)
    have hq := race_bounds (j:=3) (by norm_num)
    rw [auxiliary,lt_div_iff₀ (by linarith : 0 < race 5)]
    linarith
  refine ⟨?_,(c.old c.blindPulse (fun _ _ => true) (fun _ _ h => Or.inl h.1)).2⟩
  linarith [c.margin true,c.margin false,c.small.2,
    mul_le_mul hu.le hi.le (by norm_num) (by linarith)]
end pulse

end RenewableSelfRevision.Recovery.Tape.Desk

