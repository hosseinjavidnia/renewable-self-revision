import RenewableSelfRevision.Founding.Service
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)
open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset
variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)
variable (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower)


namespace Closure
variable {d} {Y : d.Screen} (c : d.Closure Y)
include hb hu hq hc in
theorem entire (m : ℕ) :
    (∀ y e, c.primary b u q m y e ∈ Icc 0 (i.upper^m)) ∧
    ∀ x, (u*q*Y.signed true)^m ≤ c.primary b u q m (some x) true := by
  induction m with
  | zero => simp [primary]
  | succ m ih =>
    have hv := ih.1
    have hg := ih.2
    have hc' : b ≤ i.upper := by
      cases i <;>norm_num [Plant.lower,Plant.upper] at hc ⊢ <;>linarith
    have hs := hb.trans_le hc'
    have hh := c.offered_bounds hq hv hg
    have hu' := sub_pos.mpr hu.2
    have hq' := sub_pos.mpr hq.2
    have he (x : d.Cache) := mul_le_mul hc' (hv (some x) true).2 (hv _ _).1 hs.le
    have hf (x : d.Cache) :
        (c.offered q x false (c.primary b u q m) + c.offered q x true (c.primary b u q m))/2
          ∈ Icc 0 (i.upper*i.upper^m) := by
      obtain ⟨hl,hu⟩ := (hh x false).1
      obtain ⟨hj,hk⟩ := (hh x true).1
      constructor <;>linarith
    rw [pow_succ',pow_succ']
    constructor
    · intro y e
      cases y with
      | none =>
        rw [primary]
        exact ⟨mul_nonneg hb.le (hv _ _).1,mul_le_mul hc' (hv _ _).2 (hv _ _).1 hs.le⟩
      | some x =>
        cases e
        · rw [primary]
          have hp := add_nonneg (mul_nonneg hq.1.le (hv (some x) true).1)
            (mul_nonneg hq'.le (hv (some x) false).1)
          exact ⟨mul_nonneg hb.le hp,mul_le_mul hc' ((add_le_add
              (mul_le_mul_of_nonneg_left (hv _ _).2 hq.1.le)
              (mul_le_mul_of_nonneg_left (hv _ _).2 hq'.le)).trans_eq (by ring)) hp hs.le⟩
        rw [primary,mul_assoc]
        exact ⟨add_nonneg (mul_nonneg hu'.le (mul_nonneg hb.le (hv _ _).1))
            (mul_nonneg hu.1.le (hf x).1),
          (add_le_add (mul_le_mul_of_nonneg_left (he x) hu'.le)
            (mul_le_mul_of_nonneg_left (hf x).2 hu.1.le)).trans_eq (by ring)⟩
    intro x
    rw [primary]
    have hl := (hh x true).2
    have hr := mul_le_mul_of_nonneg_left (add_le_add (hh x false).1.1 hl) hu.1.le
    have ht := mul_nonneg (mul_pos hu' hb).le (hv (some x) true).1
    change u*q*(d.μ.real (Y.take true)/2)*_ ≤ _
    linarith

def cohort (b u q : ℝ) (ν : d.Cache → ℝ) (m : ℕ) :=
  ∑ x, ν x * c.primary b u q m (some x) true

include A in
theorem active (m : ℕ) :
    c.cohort b u q (d.start F γ s l loss) m ∈
      Icc ((Y.rig A hb hu hq hc).repeated q m) (i.upper^m) := by
  obtain ⟨hv,hg⟩ := c.entire hb hu hq hc m
  obtain ⟨_,hn,hs,hh,_⟩ := d.paid_row A
  rw [cohort,Y.all_reversed A hb hu hq hc,←hs,sum_mul]
  constructor
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (hn x)
  apply le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (hv (some x) true).2 (hn x))
  rw [←sum_mul]
  have hp : 0 < i.upper := by cases i <;>norm_num [Plant.upper]
  exact mul_le_of_le_one_left (by positivity) hh.2
end Closure

end RenewableSelfRevision.Recovery.Tape.Desk

