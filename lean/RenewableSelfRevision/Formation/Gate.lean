import RenewableSelfRevision.Learning.AFM
import RenewableSelfRevision.Learning.Gate
import RenewableSelfRevision.Formation.Races

open RenewableSelfRevision.Learning Set Filter Real Topology
noncomputable section
namespace RenewableSelfRevision.Formation

/-- All losses are measured on the paid post-evaluation state before
the deployment increment. q is the loss after deployment. -/
theorem delivered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A P : E →L[ℝ] E} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ x, P (A x) = P x) {f : E → ℝ} {x g : E} {L α t η : ℝ}
    (hα : 0 < α) (hL : α*L ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hη : η ≤ t)
    (hD : 0 < f x - f (x+(-α) • A g)) (hp : P g ≠ 0)
    (hc : lossControl f x g L ((-α) • A g))
    (hv : lossControl f x g L (t • P ((-α) • A g)))
    {b p q c e : ℝ} (hb : |b-f x| ≤ e)
    (he : |p-f (x + t • P ((-α) • A g))| ≤ e)
    (hk : |c-f (x + (-α) • A g)| ≤ e) :
    let a := η * fraction A P g / 3
    let D := f x - f (x + (-α) • A g)
    let T := a * D - 2*e - (q-p)
    a * D ≤ f x - f (x + t • P ((-α) • A g)) ∧ T ≤ b-q ∧
    (2*e < D → 0 ≤ T → 0 < b-c ∧ T/(D+2*e) ≤ (b-q)/(b-c)) := by
  obtain ⟨hl,hm,hu⟩ := persistent_gain hA hP hPA hα hL ht hη hD hp hc hv
  have hh := (le_div_iff₀ hD).mp (hu.trans (hm.trans hl))
  exact ⟨hh, actual_gain hb he hh, physical_ratio hb he hk hh⟩

/-- Two detents. Retaining first-coordinate control removes the first
component of the genuine comparator, with no change to the protected
response. A certified stored gradient determines the second. -/
theorem projected {g h α r s : ℝ} (hg : 0 < g) (hh : h < 0) (ha : 0 < α)
    (φ : ℝ → ℝ) :
    let d := fun v w => -(g*v+h*w)
    let κ := h^2/(g^2+h^2)
    let full := d (-α*g) (-α*h)
    let part := d 0 (-α*h)
    0 < full ∧ 0 < κ ∧ κ < 1 ∧ part = κ * full ∧
    s < s + (-α*h) ∧ φ (r+0) = φ r := by
  dsimp only
  have h0 := sq_pos_of_ne_zero hh.ne
  have hp := sq_pos_of_pos hg
  refine ⟨by nlinarith [mul_pos ha (show 0 < g^2+h^2 by linarith)],
    by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_,
    by linarith [mul_neg_of_pos_of_neg ha hh], by simp⟩
  field_simp
  ring

/-- With the two repair clocks running after the same preparation,
the learned second rate can absorb a positive excess hazard and delay. -/
theorem write_window {r t h a b P C : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hh : 0 ≤ h) (ha : 0 < a) (hab : a < b) (hp : 0 < P) (hc : 0 < C) :
    let V := fun x => P*C*repair r h t*repair x h t
    ∃ ε : ℝ, 0 < ε ∧ ∀ k τ : ℝ, 0 < k → 0 < τ → k*τ < ε →
      V a < exp (-(k*τ)) * V b := by
  obtain ⟨hl,hu,η,hη,h⟩ := accepted_channel hr ht hh ha hab hp hc
  refine ⟨η,hη,?_⟩
  intro k τ _ _ hk
  exact h _ (lt_of_lt_of_le (by linarith) (add_one_le_exp (-(k*τ))))

end RenewableSelfRevision.Formation
