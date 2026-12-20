import RenewableSelfRevision.ReturnTime.Premium

noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} (P : Chain S) (h : Mass S) (o : S)

/-- Drift after dividing by ε and by the exit rate. h is the physical
holding mean. Marks that leave the state unchanged may be included. -/
structure Drift (P : Chain S) (h : Mass S) where
  positive : ∀ i, 0 < h i
  F : Finset S
  v : Mass S
  b : ℝ≥0∞
  finite : ∀ i, v i < ⊤
  charge : b < ⊤
  step : ∀ i, h i + act P.K v i ≤ v i + if i ∈ F then b else 0

def Barrier (W : Mass S) : Prop :=
  (∀ i, W i < ⊤) ∧ (∀ i, act P.K W i < ⊤) ∧
  ∀ i, i ≠ o → h i + act P.K W i ≤ W i

namespace Drift
variable {P h} (D : Drift P h)
include D

theorem finite_time (i : S) : h i + act P.K D.v i < ⊤ := by
  apply (D.step i).trans_lt
  rw [ENNReal.add_lt_top]
  exact ⟨D.finite i,by split_ifs;exact D.charge;exact ENNReal.zero_lt_top⟩

theorem holding (i : S) : h i < ⊤ := (ENNReal.add_lt_top.mp (D.finite_time i)).1

theorem barrier : ∃ W, Barrier P h o W := by
  obtain ⟨n,c,hc,hf⟩ := P.uniform_cost o D.F D.charge
  let U := P.cost o n
  let W := D.v + fun j => c*U j
  have hw (i : S) : act P.K W i = act P.K D.v i + c*act P.K U i := by
    unfold W
    rw [act_add,Pi.add_apply,act_mul]
  refine ⟨W,fun i => ENNReal.add_lt_top.mpr ⟨D.finite i,
    ENNReal.mul_lt_top hc (P.finite_cost o n i)⟩,?_,?_⟩
  · intro i
    rw [hw,ENNReal.add_lt_top]
    have hu : ∀ k, act P.K (P.cost o k) i < ⊤ := by
      intro k
      induction k with
      | zero => simp [Chain.cost,act,dot]
      | succ k ih =>
        rw [Chain.cost,act_add,Pi.add_apply,ENNReal.add_lt_top]
        have hv : act P.K (P.avoid o k) i ≤ act P.K 1 i := act_mono _ (P.unit o k) i
        rw [P.one] at hv
        exact ⟨ih,hv.trans_lt ENNReal.one_lt_top⟩
    exact ⟨(ENNReal.add_lt_top.mp (D.finite_time i)).2,ENNReal.mul_lt_top hc (hu n)⟩
  intro i hi
  let d := if i ∈ D.F then D.b else 0
  have hd : d + c*P.avoid o n i ≤ c := by
    unfold d
    split_ifs with h
    · exact hf i h
    rw [zero_add]
    exact mul_le_of_le_one_right' (P.unit o n i)
  have he : d+c*act P.K U i ≤ c*U i := by
    apply ENNReal.le_of_add_le_add_left hc.ne
    calc
      _ = c * (1+act P.K U i) + d := by rw [mul_add,mul_one,add_assoc,add_comm d]
      _ = c*U i + (d+c*P.avoid o n i) := by
        rw [show 1+act P.K U i = U i + P.avoid o n i from P.shift o n hi,mul_add,add_assoc,add_comm d]
      _ ≤ _ := by rw [add_comm c]; exact add_le_add_left hd _
  rw [hw,←add_assoc]
  exact (add_le_add_right (D.step i) _).trans (by rw [add_assoc];exact add_le_add_left he _)
end Drift
end RenewableSelfRevision.ReturnTime
