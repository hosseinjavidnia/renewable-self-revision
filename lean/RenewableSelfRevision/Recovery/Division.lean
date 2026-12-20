import RenewableSelfRevision.Recovery.Product
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Desk
variable (d : Desk i n ε α τ) (b : Bool)
open Guard
open Outcome
variable (s : Bool) (R : Bool → d.Ω → Path n)

def run (b : Bool) := d.actual b s (R b)
def cell (b : Bool) (y : Bool) := {w | (d.run s R b w).signal = some y}
def goal (b : Bool) := verified i (d.run s R b)
def denominator (y : Bool) := d.μ.real (d.cell s R y y) + d.μ.real (d.cell s R (!y) y)
def score (y : Bool) (E : Bool → Set d.Ω) :=
  (d.μ.real (d.cell s R y y ∩ E y)+d.μ.real (d.cell s R (!y) y ∩ E (!y))) /
    d.denominator s R y

theorem signal_mass : d.μ.real (d.cell s R b b) ∈ Icc (1-ε) 1 ∧
    d.μ.real (d.cell s R (!b) b) ≤ ε := by
  have hh := d.signal b s (R b)
  change d.μ.real (d.cell s R b b)ᶜ ≤ ε at hh
  rw [measureReal_compl (d.legal_event _),measureReal_univ_eq_one] at hh
  refine ⟨⟨by linarith,measureReal_le_one⟩,?_⟩
  apply (measureReal_mono ?_).trans (d.signal (!b) s (R (!b)))
  intro w hw he
  have h : b = !b := Option.some.inj (Eq.trans (Eq.symm hw) he)
  cases b <;> contradiction

theorem reach : d.denominator s R b ∈ Icc (1-ε) (1+ε) ∧
    0 < d.denominator s R b ∧
    d.μ.real (d.cell s R (!b) b) / d.denominator s R b ≤ ε/(1-ε) := by
  have hh := d.signal_mass b s R
  have hu : 1-ε ≤ d.denominator s R b :=
    hh.1.1.trans (le_add_of_nonneg_right measureReal_nonneg)
  have he : 0 < 1-ε := by linarith [d.small.2]
  exact ⟨⟨hu,add_le_add hh.1.2 hh.2⟩,he.trans_le hu,div_le_div₀ d.small.1.le hh.2 he hu⟩

theorem paid : d.top-ε ≤ d.μ.real (d.goal s R b) ∧
    d.goal s R b ⊆ d.cell s R b b := by
  constructor
  · have hh : d.matchRace b ⊆ d.goal s R b ∪ d.incident b := by
      intro w hw
      apply or_iff_not_imp_right.mpr
      intro hn
      have he : (d.run s R b w).raceWon := by
        rw [run,d.intact _ _ _ hn];exact hw
      exact capture _ he (d.stable b s (R b) hn).2
    have hu := (measureReal_mono (μ:=d.μ) hh).trans (measureReal_union_le ..)
    rw [(d.independent b).1] at hu
    linarith [d.margin b]
  intro w h
  have hf : (d.run s R b w).flip = b := by rw [run,actual];split <;>rfl
  exact h.1.2.1.trans (congrArg some hf)

theorem eligible (E : Bool → Set d.Ω) (h : d.goal s R b ⊆ E b) :
    i.ideal-ε ≤ d.score s R b E * (1+ε) := by
  have he : d.goal s R b ⊆ d.cell s R b b ∩ E b := subset_inter (d.paid b s R).2 h
  rw [score]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.reach b s R).1.2
    (div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (d.reach b s R).2.1.le))
  rw [div_mul_cancel₀ _ (d.reach b s R).2.1.ne']
  exact (sub_le_sub_right (terminal_ok d.final_ok).1.1 ε).trans
    ((d.paid b s R).1.trans ((measureReal_mono he).trans (le_add_of_nonneg_right measureReal_nonneg)))

theorem guard (E : Bool → Set d.Ω) (h : d.goal s R b ⊆ E b) :
    (match i with | .catalyst => (0.80:ℝ) | .exchange => 0.943) < d.score s R b E := by
  have hh := d.eligible b s R E h
  rw [←mul_lt_mul_iff_left₀ (show 0 < 1+ε by linarith [d.small.1])]
  refine lt_of_lt_of_le ?_ hh
  cases i <;>norm_num [Plant.ideal,lottery.1] <;>linarith [paired.1,d.small.2]

end Desk
end Tape
end RenewableSelfRevision.Recovery
