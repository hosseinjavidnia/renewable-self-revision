import RenewableSelfRevision.TrialAudit.Full
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open Finset
namespace Net
variable {S : Type} [Fintype S] {g : Net S}

theorem remount (z : Bool) (hr : g.raw) (hm : ∃ t, g.mount t (!z)) :
    ∃ j, Path g (g.armed z) [.flip,.unseat,.add j (!z)] (g.armed (!z)) ∧
      amount switched [.flip,.unseat,.add j (!z)] = 0 ∧
      amount input [.flip,.unseat,.add j (!z)] = 1 := by
  obtain ⟨j,hj⟩ := hm
  exact ⟨j,.next trivial (.next ⟨by simp [move,armed,steady],hr⟩
    (.next ⟨rfl,mem_univ _,hj⟩ .endAt)),rfl,rfl⟩

theorem repeated_remount (z : Bool) (hr : g.raw) (h : ∀ b, ∃ t, g.mount t b) (n : ℕ) :
    ∃ u, Path g (g.armed z) u (g.armed z) ∧ u.length = 6*n ∧
       amount switched u = 0 ∧ amount input u = 2*n ∧
       ∀ (r : State S → Op S → ℝ) (b : State S → ℝ),
         (∀ a i, g.fires a i → 0 < r a i ∧ r a i ≤ b a) → 0 < toll r b g (g.armed z) u := by
  induction n with
  | zero =>
    exact ⟨[],.endAt,by simp,rfl,by simp [amount],fun _ _ hp => Path.probability .endAt hp⟩
  | succ n ih =>
    obtain ⟨v,hv,hl,hs,hi,_⟩ := ih
    obtain ⟨i,ha,ha1,ha2⟩ := remount z hr (h _)
    obtain ⟨j,hb,hb1,hb2⟩ := remount (!z) hr (h _)
    rw [Bool.not_not] at hb hb1 hb2
    have hw := hv.append (ha.append hb)
    refine ⟨_,hw,?_,?_,?_,fun _ _ hp => hw.probability hp⟩
    · simp [hl]; omega
    · simp only [amount_add,hs,ha1,hb1]
    · simp only [amount_add,hi,ha2,hb2]; ring
end Net
end RenewableSelfRevision.TrialAudit
