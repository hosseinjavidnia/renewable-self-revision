import RenewableSelfRevision.SupplyAudit.Service

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

omit [Fintype S] in
theorem disabled {T : Type} [Fintype T] [DecidableEq T] {E : Matrix S T ℝ} {J : Matrix T T ℝ}
    (hn : positive E) (hj : NN J) (hd : J *ᵥ 1 ≤ D.b • (1:T → ℝ)) (he : E *ᵥ 1 ≤ 1)
    (hh : ∀ n : ℕ, D.b^n • D.d n = E *ᵥ (J^n *ᵥ 1)) (n : ℕ) :
    0 ≤ D.d n ∧ D.d n ≤ 1 := by
  have hp := pow_pos D.hb n
  have pos := hn.vec (positive.vec (pow_nn hj n) (show (0:T → ℝ) ≤ 1 from fun _ => zero_le_one))
  have hs : J^n *ᵥ 1 ≤ D.b^n • (1:T → ℝ) := fun i =>
    super_power (u:=1) (v:=1) hj D.hb.le (fun j _ => hd j) n (full _ i)
  have hc := hn.compare hs
  rw [←hh,mulVec_smul] at hc
  rw [←hh] at pos
  exact ⟨fun i => nonneg_of_mul_nonneg_right (pos i) hp,fun i =>
    (le_of_mul_le_mul_left (hc i) hp).trans (he i)⟩

theorem service [DecidableEq S] (hM : 0 < D.M) (hu : D.u ∈ Ioo (0:ℝ) 1) (hq : D.q ∈ Ioo (0:ℝ) 1)
    {ν : S → ℝ} (hν : 0 ≤ ν) (hL : ∀ i, D.b ≤ (D.K *ᵥ 1) i)
    (hd : ∀ n, 0 ≤ D.d n) (he : ∀ n, D.d n ≤ 1)
    (hr : D.b < peak D.K ν) (h : Bin D.M) :
    let r := rho (stock D.b D.u D.q (peak D.K ν) D.M)
    let k := exponent D.K ν
    powerBounds (fun n => ν ⬝ᵥ D.live.greedy n h.val) r k ∧
    powerBounds (fun n => ν ⬝ᵥ D.greedy n h.val) r k ∧
    powerBounds (fun n => ν ⬝ᵥ D.optimal n h.val) r k := by
  intro r k
  have eq : (fun n => ν ⬝ᵥ D.live.greedy n h.val) = Inlet.total D.K ν D.b D.u D.q h 1 := by
    funext n
    exact sum_congr rfl fun i _ => congrArg (ν i * ·) (D.powered n h i)
  have h1 := Inlet.top D.nn D.hb hu hq hM h hν hr
  rw [←eq] at h1
  have hk := (stock_gap D.hb hu hq hr hM).1
  have h2 (n) := D.bounds hν hL hd he n h.val (Nat.le_of_lt_succ h.isLt)
  exact ⟨h1,service_power D.hb hk h1 (fun n => (h2 n).1)
    (fun n => (h2 n).2.1.trans (h2 n).2.2),
    service_power D.hb hk h1 (fun n => (h2 n).1.trans (h2 n).2.1) (fun n => (h2 n).2.2)⟩

end RenewableSelfRevision.Supply.Lane
