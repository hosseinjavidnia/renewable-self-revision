import RenewableSelfRevision.Founding.Sites
import RenewableSelfRevision.Founding.Event
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset

/-- F is the measured founding mass before opening the independently
primed supply line. Only the live, fitted record is passed to the next
period. No factor here is divided by a probability of success. -/
def start (F γ : ℝ) (s : Bool) (l : ℕ) (loss : d.Cache → ℝ) (x : d.Cache) :=
  F*γ*d.startRow s l loss x

structure Ready (F γ : ℝ) (s : Bool) (l : ℕ) (loss : d.Cache → ℝ) : Prop where
  hall : F ∈ Ioc (0:ℝ) 1
  prime : γ ∈ Ioc (0:ℝ) 1
  tests : (0.51:ℝ)^l < 0.001
  cover : d.Support s l loss

variable {F γ b u q : ℝ} {s : Bool} {l : ℕ} {loss : d.Cache → ℝ}
variable (A : d.Ready F γ s l loss)

def entrant (s : Bool) (l : ℕ) (loss : d.Cache → ℝ) := ∑ x, d.startRow s l loss x

include A in
theorem paid_row :
    d.entrant s l loss ∈ Ioc (0.995:ℝ) 1 ∧
    0 ≤ d.start F γ s l loss ∧
    ∑ x, d.start F γ s l loss x = F*γ*d.entrant s l loss ∧
    (∑ x, d.start F γ s l loss x) ∈ Ioc (0:ℝ) 1 ∧
    ∃ x, 0 < d.start F γ s l loss x := by
  obtain ⟨hl,hu⟩ := d.start_bounds A.tests A.cover
  have hw : 0 < d.entrant s l loss := lt_trans (by norm_num) hl.1
  have he : ∑ x, d.start F γ s l loss x = F*γ*d.entrant s l loss := by
    rw [entrant,mul_sum];rfl
  have hg := mul_pos A.hall.1 A.prime.1
  have hn := mul_le_one₀ A.hall.2 A.prime.1.le A.prime.2
  have hz : 0 < ∑ x, d.start F γ s l loss x := he.symm ▸ (mul_pos hg hw)
  refine ⟨hl,fun x => mul_nonneg hg.le (hu x).1,he,⟨hz,he.trans_le
    (mul_le_one₀ hn hw.le hl.2)⟩,?_⟩
  by_contra! h
  exact hz.not_ge (sum_nonpos fun x _ => h x)

include A in
theorem real_record {x : d.Cache} (h : 0 < d.start F γ s l loss x) :
    ∃ (w : d.Ω) (h : w ∈ d.steady true), x = d.login s (d.records h) := by
  have hpos := pos_of_mul_pos_right h (mul_pos A.hall.1 A.prime.1).le
  exact d.comes_from (hpos.trans_le ((d.start_bounds A.tests A.cover).2 x).2)

namespace Screen
variable {d} (Y : d.Screen)
def rig (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : b < i.lower) : Machine d.Cache b u q i.lower i.upper :=
  Y.row.machine hb hu hq hc i.bounds.2.2.2.2.1 (d.start F γ s l loss)
    (d.paid_row A).2.1 (d.paid_row A).2.2.2.2

end Screen
end RenewableSelfRevision.Recovery.Tape.Desk

