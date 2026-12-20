import RenewableSelfRevision.Founding.Direction
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Commit RenewableSelfRevision.JointLearning Outcome
variable {d} (Y : d.Screen)
namespace Screen

/-- On a powered reversal the address actually written has the
orientation reached by the projected actuator, with the old duty
intact. The gradient tolerances refer to both measured columns. -/
theorem operative_gain (R : d.Cache → Bool → d.Ω → Path n)
    (x : d.Cache) {w : d.Ω} (hw : w ∈ Y.take true)
    (W b j k : Four) (θ z : V) {a h G : ℝ} (hd : Direction (sign x.1) a h G)
    (hj : |gradient W j-a| ≤ G/10) (hk : |gradient W k-h| ≤ G/10)
    (hx : θ true = sign x.1) (hz : z false = 0) (ht : |(θ+z) true| ≤ 1)
    (p c o : ℝ) (hp : 4 < dist p c) (ha : 4 < dist o p) (hc : 4 < dist o c)
    {f : ℝ} (hf : 0 < f) :
    let g := rateRow W j k
    let Δ := (-(2/max |g false| |g true|)) • g
    let F := Commit.loss W b j k θ 0
    let T := Learning.residual (node p) (node c) (z-P Δ) (Δ-P Δ)
    let y := d.update x true w
    let duty := outcome i (d.run x.1 (R x) true w)
    (θ+P Δ) true = sign y.1 ∧ y.1 ≠ x.1 ∧ y.1 = duty.installed ∧
    duty.released ∧ duty.newRecord ∧ duty.validated ∧ duty.service ∧
    duty.work ∧ duty.apparatus ∧ duty.clean ∧
    (d.record f hf y).fixedSlope = (d.record f hf x).fixedSlope ∧
    0 < F θ - F (θ+Δ) ∧ (F θ - F (θ+P Δ))/(F θ - F (θ+Δ)) ∈ Ioo (0.99:ℝ) 1 ∧
    θ+P Δ+T c = θ+Δ ∧ θ+P Δ+T p = θ+z ∧ θ+P Δ+T o = θ+P Δ ∧
    (∀ D h t (r : ℝ), behaviour D h t (θ+r • P Δ) = behaviour D h t θ) := by
  intro g Δ F T y duty
  obtain ⟨h₁,h₂⟩ := hd.estimate hj hk
  obtain ⟨ha',_,_,_,he,hb,_,hq,hr,h₀,h₃,h₄,_,_,_,_,h₅⟩ :=
    Recovery.switch W b j k θ z hd.sign hx hz ht h₁ h₂ p c o hp ha hc
  have H := Y.upper true x.1 (R x) hw
  have hv := d.transferred (d.record f hf x) (R x) true H
  rw [←d.inherited f hf R x true w H] at hv
  obtain ⟨hu,hy,hs,hm,hl,hn,hv,_⟩ := hv
  obtain ⟨hi,hj',hk',ht',_⟩ := hv rfl
  change y.1 ≠ x.1 at hi
  have hxy : -sign x.1 = sign y.1 := by
    cases ex : x.1 <;> cases ey : y.1 <;> simp_all only [ne_eq,sign,Bool.false_eq_true,
      if_false,if_true,neg_neg,not_true_eq_false,not_false_eq_true]
  exact ⟨ha'.trans hxy,hi,hy,hj',hk',ht',hs,hl,hm,hn,hu,he.symm ▸ hb,hq.symm ▸ hr,h₀,h₃,h₄,h₅⟩

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk
