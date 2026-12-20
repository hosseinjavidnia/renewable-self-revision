import RenewableSelfRevision.Recovery.Stability
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
namespace Horizon
variable {S A : Type*} [Fintype S] (D B : Decision S A) (c : S → ℝ)

variable [Fintype A] (T : ∀ n, (cycle D B n).Alter)

theorem compare {N : ℕ} (h : Bounds D B c i ε) (he : small N ε)
    (late : ∀ j < N, ∀ s a, 0 < (T (2*j)).K s a → a ≠ D.choice s →
      D.leaf 1 s a ≤ 1 ∧ D.leaf 1 s a+0.00022 < D.truthful c s)
    (start : ∀ j < N, ∀ s a, 0 < (T (2*j+1)).K s a → a ≠ B.choice s →
      c s = 1 ∧ B.leaf (D.truthful 1) s a ≤ material i) :
    attacked (cycle D B) T 1 (2*N) ≤ run D B N ∧
    ∀ s, changed (cycle D B) T (2*N) s →
      attacked (cycle D B) T 1 (2*N) s < run D B N s := by
  rw [← (alternating D B N).1]
  apply Reached.feedback
  intro m hm s a ha
  let j := m/2
  have hj : j < N := by unfold j;omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := alternating D B j
  rcases show m = 2*j ∨ m = 2*j+1 by unfold j;omega with e|e
  · rw [e] at ha
    rw [e,h₁,h₃]
    intro hc
    obtain ⟨ht,hg⟩ := late j hj s a ha hc
    exact robust D B c h he hj.le s a ht hg
  rw [e] at ha
  rw [e,h₂,h₄]
  intro hc
  obtain ⟨ht,hg⟩ := start j hj s a ha hc
  have hu : material i ≤ 1 := by cases i <;>norm_num [material]
  refine early D B c h he hj.le s a (hg.trans hu) ?_
  have hi : material i+0.00022 < rate i-2*ε := by
    cases i <;>norm_num [material,rate] <;>linarith [h.tol.2,paired.1,Exchange.exp10]
  have hw := h.funded s
  rw [ht,mul_one] at hw
  exact ((add_le_add_right hg _).trans_lt hi).trans_le hw

end Horizon
end RenewableSelfRevision.Recovery
