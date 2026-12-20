import RenewableSelfRevision.Renewal.Funding
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory

/-!
Single pressure seat. The tested service is a productive pulse before
competing loss in a fixed window. The incumbent may hold the old duty
without the spare. The later initiation guard is tested separately.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal

/-- Productive first-arrival density under a constant rate and an independent
competing loss, integrated to the end of the service window. -/
def pulse (k b t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, k * Real.exp (-(k+b)*u)

theorem pulse_eq {k b : ℝ} (t : ℝ) (hk : 0 < k) (hb : 0 ≤ b) :
    pulse k b t = k/(k+b) * (1-Real.exp (-(k+b)*t)) := by
  have hn := ne_of_gt (add_pos_of_pos_of_nonneg hk hb)
  rw [pulse, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hn),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_neg, div_eq_mul_inv]
  ring

theorem pulse_pos {k b t : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (ht : 0 < t) :
    0 < pulse k b t := by
  have hs := add_pos_of_pos_of_nonneg hk hb
  rw [pulse_eq t hk hb]
  exact mul_pos (div_pos hk hs)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) ht)))

theorem pulse_strict {k k' b t : ℝ} (hk : 0 < k) (hkk : k < k') (hb : 0 ≤ b) (ht : 0 < t) :
    pulse k b t < pulse k' b t := by
  have hk' := lt_trans hk hkk
  have hs := add_pos_of_pos_of_nonneg hk hb
  have hs' := add_pos_of_pos_of_nonneg hk' hb
  have hratio : k / (k+b) ≤ k' / (k'+b) := by
    rw [div_le_div_iff₀ hs hs']
    linarith [mul_le_mul_of_nonneg_right hkk.le hb]
  have hw : 1-Real.exp (-(k+b)*t) < 1-Real.exp (-(k'+b)*t) := by
    have hg := mul_lt_mul_of_pos_right (show -(k'+b) < -(k+b) by linarith) ht
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr hg) _
  have hx := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) ht))
  rw [pulse_eq t hk hb, pulse_eq t hk' hb]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hratio hx.le)
    (mul_lt_mul_of_pos_left hw (div_pos hk' hs'))

variable {T : Type}

structure Seat (T : Type) where
  active : Option T
  spare : Option T
  apparatus : Bool
  cleared : Bool
  work : ℕ

namespace Seat

def ablate [DecidableEq T] (x : Seat T) (token : T) : Seat T :=
  { x with
    active := if x.active = some token then none else x.active
    spare := if x.spare = some token then none else x.spare }

/-- Defined on the guarded source states below. Promotion consumes
the apparatus and ejects the incumbent. -/
def install (x : Seat T) (h : ℕ) : Seat T :=
  ⟨x.spare, none, false, false, x.work - h⟩

def rebuildAfterDuty (x : Seat T) (repair g : ℕ) : Seat T :=
  { x with apparatus := true, cleared := true, work := x.work - repair - g }

/-- No pulse can come through an empty sole seat. -/
def duty (x : Seat T) (rate : T → ℝ) (b t : ℝ) : ℝ :=
  match x.active with
  | none => 0
  | some token => pulse (rate token) b t

theorem reversal [DecidableEq T] (o i : T) (hne : o ≠ i) (rate : T → ℝ)
    {b t₀ t₁ : ℝ} (ho : 0 < rate o) (hi : 0 < rate i) (hb : 0 ≤ b)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) {w h : ℕ} (hpay : h ≤ w) :
    let x : Seat T := ⟨some o, some i, true, false, w⟩
    let y := x.install h
    0 < x.duty rate b t₀ ∧ (x.ablate o).duty rate b t₀ = 0 ∧
    0 < (x.ablate i).duty rate b t₀ ∧
    0 < y.duty rate b t₁ ∧ 0 < (y.ablate o).duty rate b t₁ ∧
    (y.ablate i).duty rate b t₁ = 0 ∧
    y.work + h = w ∧ y.spare = none ∧ y.apparatus = false := by
  simp [install, duty, ablate, hne, Ne.symm hne, pulse_pos ho hb ht₀,
        pulse_pos hi hb ht₁, Nat.sub_add_cancel hpay]

/-- Opening requires closure, a seated constructor, a restored test apparatus,
enough internal work, and the specified inlet requirement. -/
def opening (x : Seat T) (build pellet needPellet : ℕ) : Prop :=
  x.active ≠ none ∧ x.spare = none ∧ x.apparatus = true ∧ x.cleared = true ∧
    build ≤ x.work ∧ needPellet ≤ pellet

theorem successor_opening (o i : T) (w h repair g build pellet needPellet : ℕ)
    (paid : w ≥ h + repair + g) :
    let x : Seat T := ⟨some o, some i, true, false, w⟩
    let y := (x.install h).rebuildAfterDuty repair g
    y.opening build pellet needPellet ↔
      h + repair + g + build ≤ w ∧ needPellet ≤ pellet := by
  simp [opening, install, rebuildAfterDuty]
  omega

end Seat
end RenewableSelfRevision.Renewal
