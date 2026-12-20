import RenewableSelfRevision.HistoricalFamilyAudit.Physical
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit.Funding
open Filter Topology Finset

/-- Conversion moves existing stock. Its contribution to dissipation is zero. -/
theorem transfer (parent seed rest : ℝ) :
    (parent-1) + (seed+1) + rest = parent+seed+rest := by ring

/-- Distinct completions are assigned distinct irreversible transactions.
The transaction can precede the completion by arbitrarily many events. -/
theorem bound {ε B W : ℝ} (hε : 0 < ε)
    (w : ℕ → ℝ) (hw : ∀ i,0 ≤ w i) (T : ℕ)
    (meter : W + ∑ i ∈ range T,w i ≤ B) (hW : 0 ≤ W)
    (K : ℕ) (f : Fin K → ℕ) (hf : Function.Injective f)
    (past : ∀ i,f i<T) (debit : ∀ i,ε ≤ w (f i)) :
    K ≤ ⌊B/ε⌋₊ := by
  have he : (K:ℝ)*ε ≤ ∑ i ∈ range T,w i := by
    calc
      _ = ∑ _i : Fin K,ε := by simp
      _ ≤ ∑ i : Fin K,w (f i) := sum_le_sum (fun i _ => debit i)
      _ = ∑ j ∈ univ.image f,w j := (sum_image hf.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (past i)) (fun j _ _ => hw j)
  exact Nat.le_floor ((le_div_iff₀ hε).mpr (by linarith))

/-- If all intervals on a cofinal ancestral path have active support,
there is uninterrupted support at every time from the first qualification.
The interval can join a parent to an as-yet unqualified child. -/
theorem continuity {V : Type*} (z : ℕ → V) (t : V → ℝ)
    (birth : V → ℝ) (active : V → ℝ → Prop)
    (after : ∀ n,t (z n) ≤ birth (z (n+1)))
    (hold : ∀ n,∀ x ∈ Set.Icc (t (z n)) (birth (z (n+1))),active (z n) x)
    (raw : ∀ n,∀ x ∈ Set.Icc (birth (z (n+1))) (t (z (n+1))),active (z (n+1)) x)
    (unbounded : Tendsto (t ∘ z) atTop atTop) :
    ∀ x,t (z 0) ≤ x → ∃ n,active (z n) x := by
  intro x hx
  obtain ⟨k,hk⟩ := (unbounded.eventually (eventually_ge_atTop x)).exists
  change x ≤ t (z k) at hk
  induction k with
  | zero => exact ⟨0,hold 0 x ⟨hx,hk.trans (after _)⟩⟩
  | succ k ih =>
    rcases le_total x (t (z k)) with h|h
    · exact ih h
    rcases le_total x (birth (z (k+1))) with h'|h'
    · exact ⟨k,hold k x ⟨h,h'⟩⟩
    exact ⟨k+1,raw k x ⟨h',hk⟩⟩

end RenewableSelfRevision.HistoricalFamilyAudit.Funding
