import RenewableSelfRevision.Founding.ActiveLaw
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
open Guard Outcome
variable (R : d.Cache → Bool → d.Ω → Path n) (D : ℝ)

variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)
variable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)

theorem powers_mono {S : Type} [Fintype S] [DecidableEq S] (K P : Matrix S S ℝ)
    (hK : NN K) (hP : NN P) (h : ∀ i j, K i j ≤ P i j) (ν : S → ℝ)
    (hν : 0 ≤ ν) (m : ℕ) : Sparse.survival K ν m ≤ Sparse.survival P ν m := by
  have he (m : ℕ) : K^m *ᵥ 1 ≤ P^m *ᵥ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',←mulVec_mulVec,←mulVec_mulVec]
      apply le_trans (monotone_vec hK ih)
      exact fun x => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
        (h x y) (vec_nn (pow_nn hP m) (show (0:S → ℝ) ≤ 1 from fun _ => zero_le_one) y)
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he m x) (hν x)

theorem still_active (Y : d.Screen) (j : ℕ) :
    let T := d.usable A R D hb hu hq hc
    let V := Y.rig A hb hu hq hc
    V.returns j ≤ T.returns j := by
  intro T V
  have hK := slots_nn V.nn hb.le (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hq)
  have hP := slots_nn T.nn hb.le (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hq)
  refine powers_mono _ _ hK hP ?_ (atFull T.ν) T.commissioned.1 _
  rintro ⟨r,x⟩ ⟨t,z⟩
  have hh : V.K x z ≤ T.K x z := (d.nested R D Y).1 _ _
  have hx := hu.1
  have hy := hq.1
  have hz := sub_pos.mpr hq.2
  cases r
  · exact le_rfl
  cases t
  · exact mul_le_mul_of_nonneg_left hh (mul_nonneg hx.le hz.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (mul_nonneg hx.le hy.le))

theorem all_laws (j : ℕ) :
    let U := d.usable A R D hb hu hq hc
    let V := d.matchedAll.rig A hb hu hq hc
    let P := (d.matchedAll.latchAt R D).cohort b u q (d.start F γ s l loss)
    V.returns j ≤ U.returns j ∧ U.returns j ≤ P j ∧
    P j ≤ i.upper^j ∧ (∀ r : ℝ, (∀ m, r ≤ P m) → r ≤ 0) := by
  intro U V P
  have ht := (d.matchedAll.latchAt R D).active A hb hu hq hc
  refine ⟨d.still_active R D A hb hu hq hc _ j,d.operating_service R D A hb hu hq hc j,
    (ht j).2,fun r h => ?_⟩
  have hp : 0 ≤ i.upper := by cases i <;>norm_num [Plant.upper]
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hp i.bounds.2.2.2.2.1)
    (fun m => (h m).trans (ht m).2)

end RenewableSelfRevision.Recovery.Tape.Desk

