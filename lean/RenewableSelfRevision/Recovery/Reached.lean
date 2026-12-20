import RenewableSelfRevision.Recovery.Policy
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
namespace Reached
variable {S A : Type*} [Fintype S] [Fintype A] {D : Decision S A}

/-- A physically unavailable command is coded as the fallback actually
executed. A dead branch has no further row. -/
def improves (k : D.Alter) (v : S → ℝ) :=
  ∀ s a, 0 < k.K s a → a ≠ D.choice s → D.leaf v s a < D.truthful v s

theorem regret (k : D.Alter) {v : S → ℝ} (h : improves k v) (s : S) (a : A) :
    0 ≤ k.K s a * (D.truthful v s - D.leaf v s a) ∧
    (0 < k.K s a → a ≠ D.choice s → 0 < k.K s a * (D.truthful v s - D.leaf v s a)) := by
  rcases (k.nn s a).eq_or_lt with he|he
  · simp [←he]
  by_cases ha : a = D.choice s
  · simp [ha,truthful]
  have hp := mul_pos he (sub_pos.mpr (h s a he ha))
  exact ⟨hp.le,fun _ _ => hp⟩

theorem step (k : D.Alter) {v w : S → ℝ} (hv : 0 ≤ v) (hw : w ≤ v)
    (h : improves k v) (s : S) :
    0 ≤ k.loss v s ∧ k.loss v s ≤ D.truthful v s - k.eval w s ∧
    (∀ a, 0 < k.K s a → a ≠ D.choice s → 0 < k.loss v s) := by
  have hh (a : A) (_ : a ∈ Finset.univ) := (regret k h s a).1
  refine ⟨Finset.sum_nonneg hh,?_,fun a ha hb =>
    Finset.sum_pos' hh ⟨a,Finset.mem_univ _,(regret k h s a).2 ha hb⟩⟩
  rw [k.difference]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
    mul_nonneg (k.nn s a) (sub_nonneg.mpr (k.guard_bound hv hw s a)))

theorem feedback (F : ℕ → Decision S A) (K : ∀ n, (F n).Alter)
    (n : ℕ) (h : ∀ m < n, improves (K m) (reference F 1 m)) :
    attacked F K 1 n ≤ reference F 1 n ∧
      ∀ s, changed F K n s → attacked F K 1 n s < reference F 1 n s := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ he => he.elim⟩
  | succ n ih =>
    obtain ⟨hi,hg⟩ := ih (fun m hm => h m (by omega))
    have hn := Decision.nonneg F zero_le_one n
    have hh := step (K n) hn hi (h n (by omega))
    constructor
    · exact fun s => sub_nonneg.mp ((hh s).1.trans (hh s).2.1)
    intro s hs
    obtain ⟨a,ha,ha'|⟨x,hx,hx'⟩⟩ := hs
    · exact sub_pos.mp (((hh s).2.2 a ha ha').trans_le (hh s).2.1)
    exact sub_pos.mp ((hh s).1.trans_lt ((K n).later hn hi ha hx (hg x hx')))

end Reached
end RenewableSelfRevision.Recovery
