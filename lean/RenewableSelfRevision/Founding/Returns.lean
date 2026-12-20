import RenewableSelfRevision.Founding.Entry
import RenewableSelfRevision.Ensemble.Currents
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} {d : Desk i n ε α τ}
namespace Screen
variable (Y : d.Screen)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)
variable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)

def signed (e : Bool) := d.μ.real (Y.take e) / 2
def massBoth := Y.signed false + Y.signed true

theorem signs (e : Bool) :
    i.lower/2 < Y.signed e ∧ Y.signed e ≤ i.upper/2 := by
  obtain ⟨hl,hh⟩ := Y.bounds e
  exact ⟨by unfold signed;linarith [i.bounds.2.1],by unfold signed;linarith⟩

theorem uniform_row (x : d.Cache) :
    ((Y.rig A hb hu hq hc).K *ᵥ 1) x = Y.massBoth ∧
    ((Y.rig A hb hu hq hc).J *ᵥ 1) x = Y.signed true := by
  let T := Y.row
  have hh (e : Bool) := T.disintegrate x e (A:=T.restore x e) Subset.rfl (T.measuredR x e)
  change (T.K *ᵥ 1) x = _ ∧ (T.J *ᵥ 1) x = _
  constructor
  · simp only [Readmission.K,mulVec,dotProduct,Pi.one_apply,mul_one,of_apply,←sum_div,
      sum_add_distrib,hh,add_div]
    rfl
  · simp only [Readmission.J,mulVec,dotProduct,Pi.one_apply,mul_one,of_apply,←sum_div,
      T.disintegrate x true (T.marked x) (T.measuredJ x)]
    rfl

theorem calibrated_price :
    (Y.rig A hb hu hq hc).root = Y.massBoth := by
  let T := Y.rig A hb hu hq hc
  obtain ⟨x,hx⟩ := T.start
  have he (y : d.Cache) : (T.K *ᵥ 1) y = Y.massBoth := (Y.uniform_row A hb hu hq hc y).1
  have hv : 0 < Y.massBoth := i.bounds.1.trans_le ((T.row x).1.trans_eq (he x))
  exact le_antisymm (RenewableSelfRevision.Supply.upper T.nn (v:=1) (fun _ => one_pos) hv.le
      (fun j _ => by simpa using (he j).le))
    (RenewableSelfRevision.Supply.lower T.nn (w:=1) ⟨x,⟨x,hx,.refl⟩,one_pos⟩
      (fun j _ => by simpa using (he j).ge))

theorem all_reversed (m : ℕ) :
    (Y.rig A hb hu hq hc).repeated q m =
      F*γ*d.entrant s l loss * (u*q*Y.signed true)^m := by
  let T := Y.rig A hb hu hq hc
  have h (m : ℕ) : (((u*q) • T.J)^m *ᵥ 1) = ((u*q*Y.signed true)^m) • (1 : d.Cache → ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,smul_mulVec]
      ext x
      simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
      rw [show (T.J *ᵥ 1) x = Y.signed true from (Y.uniform_row A hb hu hq hc x).2]
      ring
  change T.ν ⬝ᵥ (((u*q) • T.J)^m *ᵥ 1) = _
  simp only [h,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,←sum_mul]
  rw [show ∑ x, T.ν x = _ from (d.paid_row A).2.2.1]

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk

