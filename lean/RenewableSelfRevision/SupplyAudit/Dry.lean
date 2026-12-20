import RenewableSelfRevision.Supply.Perturb
import RenewableSelfRevision.SupplyAudit.Service

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

theorem disabled_bound {T : Type} [Fintype T] [DecidableEq T] {E : Matrix S T ℝ}
    {J : Matrix T T ℝ} (hn : positive E) (hj : NN J) (hd : J *ᵥ 1 ≤ D.b • (1:T → ℝ))
    (he : D.K *ᵥ 1 + E *ᵥ 1 ≤ 1) (hh : ∀ n : ℕ, D.b^n • D.d n = E *ᵥ (J^n *ᵥ 1))
    (n : ℕ) (i : S) : (D.K *ᵥ 1) i + D.d n i ≤ 1 := by
  have hs : J^n *ᵥ 1 ≤ D.b^n • (1:T → ℝ) := fun j =>
    super_power (u:=1) (v:=1) hj D.hb.le (fun j _ => hd j) n (full _ j)
  have hc := hn.compare hs
  rw [←hh,mulVec_smul] at hc
  exact le_trans (add_le_add le_rfl (le_of_mul_le_mul_left (hc i) (pow_pos D.hb _))) (he i)

theorem no_offers (hu : D.u = 0) (n h : ℕ) (i : S) : D.optimal n h i = D.b^n := by
  induction n generalizing h with
  | zero => simp [optimal]
  | succ n ih => simp [optimal,hu,bypass,fill,ih]; ring

end RenewableSelfRevision.Supply.Lane
