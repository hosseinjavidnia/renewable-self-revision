import RenewableSelfRevision.Inspection.Lift

/-! Conditional leaf values with arbitrary hidden fallback or abort laws.
o denotes prior odds of the opposite draw against the reported draw.
The report and its denominator are the same for all commands. -/
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical ENNReal
open MeasureTheory ProbabilityTheory RenewableSelfRevision.Predictor
open Guard Outcome

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ) (b : Bool)

variable {Z : Type*} [MeasurableSpace Z] {d}
namespace Lines
variable (L : ∀ b, d.Link b Z) (Y : Bool → Set Z) (y : Bool) (o : ℝ)


def denom := (L y).ν.real (Y y) + o*(L (!y)).ν.real (Y (!y))

def given (E : Bool → Set Z) :=
  ((L y).ν.real (Y y ∩ E y) + o*(L (!y)).ν.real (Y (!y) ∩ E (!y))) /
  denom L Y y o

structure Report : Prop where
  same : (L y).clean ⊆ Y y
  other : Y (!y) ⊆ (L (!y)).bad

theorem reached {s : Bool} (x : Bool → Z → Path n)
    (h : ∀ b, (L b).Traced s (x b)) :
    Report L (fun b => {z | (x b z).signal = some y}) y := by
  refine ⟨fun z hz => (h y).delivered hz,?_⟩
  intro z hz
  by_contra he
  have ha := Option.some.inj ((h (!y)).delivered (z:=z) he |>.symm.trans hz)
  cases y <;> contradiction

namespace Report
variable {L Y y} (r : Report L Y y)
include r

theorem counts : 1-2*ε ≤ (L y).ν.real (Y y) ∧ (L (!y)).ν.real (Y (!y)) ≤ 2*ε :=
  ⟨(L y).clean_mass.trans (measureReal_mono r.same),
    (measureReal_mono r.other).trans (L (!y)).expense_bound⟩

theorem bounds (ho : 0 ≤ o) :
    0 < denom L Y y o ∧ denom L Y y o ∈ Icc (1-2*ε) (1+o*(2*ε)) := by
  have he : 1-2*ε ≤ denom L Y y o :=
    r.counts.1.trans (le_add_of_nonneg_right (mul_nonneg ho measureReal_nonneg))
  exact ⟨lt_of_lt_of_le (by linarith [d.small.2]) he,he,
    add_le_add measureReal_le_one (mul_le_mul_of_nonneg_left r.counts.2 ho)⟩

theorem posterior (ho : 0 ≤ o) :
    o*(L (!y)).ν.real (Y (!y)) / denom L Y y o ≤ o*(2*ε)/(1-2*ε) :=
  div_le_div₀ (mul_nonneg ho (by linarith [d.small.1])) (mul_le_mul_of_nonneg_left r.counts.2 ho)
    (by linarith [d.small.2]) (r.bounds o ho).2.1

theorem range (ho : 0 ≤ o) (E : Bool → Set Z) :
    given L Y y o E ∈ Icc (0:ℝ) 1 := by
  have hp := (r.bounds o ho).1
  exact ⟨div_nonneg (add_nonneg measureReal_nonneg (mul_nonneg ho measureReal_nonneg)) hp.le,
    (div_le_one hp).mpr (add_le_add (measureReal_mono inter_subset_left)
      (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) ho))⟩

theorem floor (ho : 0 ≤ o) (F : Bool → Set Z) (hf : (L y).ticket ⊆ F y) :
    d.top-(1+o)*(2*ε) ≤ given L Y y o F := by
  have hl : (L y).ticket ⊆ Y y ∩ F y :=
    subset_inter (inter_subset_left.trans r.same) hf
  have hu : d.top-2*ε ≤ given L Y y o F * denom L Y y o := by
    rw [given,div_mul_cancel₀ _ (r.bounds o ho).1.ne']
    exact (L y).ticket_lower.trans ((measureReal_mono hl).trans
      (le_add_of_nonneg_right (mul_nonneg ho measureReal_nonneg)))
  linarith [mul_le_mul_of_nonneg_left (r.bounds o ho).2.2 (r.range o ho F).1,
    mul_le_mul_of_nonneg_right (r.range o ho F).2 (mul_nonneg ho (show 0 ≤ 2*ε by linarith [d.small.1]))]

theorem ceiling (ho : 0 ≤ o) (E : Bool → Set Z) (A : Set d.Ω)
    (he : ∀ z ∈ Y y ∩ E y, z ∈ (L y).clean → (L y).proj z ∈ A) :
    given L Y y o E ≤ d.μ.real A + (2+o)*(2*ε) := by
  have hl : given L Y y o E * denom L Y y o ≤ d.μ.real A + 2*ε + o*(2*ε) := by
    rw [given,div_mul_cancel₀ _ (r.bounds o ho).1.ne']
    exact add_le_add ((L y).outside _ _ he)
      (mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_left).trans r.counts.2) ho)
  linarith [mul_le_mul_of_nonneg_left (r.bounds o ho).2.1 (r.range o ho E).1,
    mul_le_mul_of_nonneg_right (r.range o ho E).2 d.small.1.le]

theorem live (ho : o ∈ Icc (0:ℝ) 199) (F : Bool → Set Z) (hf : (L y).ticket ⊆ F y) :
    (match i with | .catalyst => (0.80:ℝ) | .exchange => 0.943) < given L Y y o F := by
  refine lt_of_lt_of_le ?_ (r.floor o ho.1 F hf)
  have he : i.ideal ≤ d.top := (terminal_ok d.final_ok).1.1
  have hu := mul_le_mul_of_nonneg_right ho.2 d.small.1.le
  cases i <;>norm_num [Plant.ideal,lottery.1] at he ⊢ <;>
    linarith [paired.1,d.small.2]

end Report

end Lines

end RenewableSelfRevision.Recovery.Tape.Desk

